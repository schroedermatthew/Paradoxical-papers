import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Paper7.Packing

/-! # Paper 7, §2.1. Doubling by finitely many translates of the omissions

An input first enters the omitted set using the least available move. The
move number and the copy number specify a layer of the forward iterates.
-/

open Function Set Classical

namespace Paper7

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Doubling

/-- The layers F^[n](D) are disjoint, and within a layer the starting point
is determined by the endpoint. -/
theorem layers {A : Type*} {F : A → A} (hi : Injective F) {x y : A}
    (hx : x ∉ range F) (hy : y ∉ range F) {n m : ℕ} (h : F^[n] x = F^[m] y) :
    n = m ∧ x = y := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl, h⟩
    | succ m =>
      rw [iterate_succ_apply'] at h
      exact (hx ⟨_, h.symm⟩).elim
  | succ n ih =>
    cases m with
    | zero =>
      rw [iterate_succ_apply'] at h
      exact (hy ⟨_, h⟩).elim
    | succ m =>
      rw [iterate_succ_apply', iterate_succ_apply'] at h
      obtain ⟨h₁,h₂⟩ := ih (hi h)
      exact ⟨congrArg Nat.succ h₁,h₂⟩

/-- Least available label, including a Borel description of each fiber. -/
private theorem first {A : Type*} [MeasurableSpace A] {n : ℕ} (P : Fin n → A → Prop)
    (hm : ∀ i, MeasurableSet {x | P i x}) (he : ∀ x, ∃ i, P i x) :
    ∃ c : A → Fin n, (∀ x, P (c x) x) ∧ ∀ i, MeasurableSet {x | c x = i} := by
  let S := fun x => Finset.univ.filter (fun i => P i x)
  have mem (i x) : i ∈ S x ↔ P i x := by simp [S]
  have ne (x) : (S x).Nonempty := (he x).imp fun i hi => (mem _ _).mpr hi
  let c := fun x => (S x).min' (ne x)
  have hit (x) : P (c x) x := (mem _ _).mp (Finset.min'_mem _ _)
  have le (x i) (h : P i x) : c x ≤ i := Finset.min'_le _ _ ((mem _ _).mpr h)
  refine ⟨c, hit, fun i => ?_⟩
  have eq : {x | c x = i} = {x | P i x} ∩ ⋂ j : Fin n, ⋂ (_ : j < i), {x | P j x}ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · rintro rfl
      exact ⟨hit x, fun j hj h => hj.not_ge (le x j h)⟩
    · rintro ⟨hi,hj⟩
      exact le_antisymm (le x i hi) (le_of_not_gt (fun h => hj _ h (hit x)))
  rw [eq]
  exact (hm i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hm j).compl)

private theorem iterated (w : X → G) (hw : (range w).Finite)
    (hm : ∀ g, MeasurableSet {x | w x = g}) (hF : Measurable (fun x => w x • x))
    (n : ℕ) :
    ∃ v : X → G, (range v).Finite ∧ (∀ g, MeasurableSet {x | v x = g}) ∧
      ∀ x, v x • x = (fun y => w y • y)^[n] x := by
  let F := fun y => w y • y
  induction n with
  | zero =>
    refine ⟨fun _ => 1, (finite_singleton 1).subset ?_, ?_, fun x => one_smul G x⟩
    · rintro _ ⟨x,rfl⟩
      rfl
    · intro g
      by_cases h : (1 : G) = g <;> simp [h]
  | succ n ih =>
    obtain ⟨v,hv,hvm,hve⟩ := ih
    let u := fun x => w (F^[n] x) * v x
    refine ⟨u, ((hw.prod hv).image (fun p => p.1 * p.2)).subset ?_, ?_, ?_⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨(w (F^[n] x), v x), ⟨mem_range_self _, mem_range_self _⟩, rfl⟩
    · intro g
      have eq : {x | u x = g} = ⋃ t ∈ range v,
          {x | v x = t} ∩ (F^[n] ⁻¹' {y | w y = g * t⁻¹}) := by
        ext x
        simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
        constructor
        · intro h
          exact ⟨_, mem_range_self x, rfl, eq_mul_inv_of_mul_eq h⟩
        · rintro ⟨t,_,ht,h⟩
          simp [u,ht,h]
      rw [eq]
      exact MeasurableSet.biUnion hv.countable fun t _ =>
        (hvm t).inter ((hm _).preimage (hF.iterate n))
    · intro x
      unfold u
      rw [mul_smul, hve, iterate_succ_apply']

end Doubling

/-- Use the second copy as a uniform finite list of moves into the omissions
of the first copy. -/
theorem cover_of_doubling (h : Packs G X 2 1) :
    ∃ w : X → G, (range w).Finite ∧ (∀ g, MeasurableSet {x | w x = g}) ∧
      Injective (fun x => w x • x) ∧
      ∃ T : Set G, T.Finite ∧ ∀ x : X, ∃ t ∈ T, t • x ∉ range (fun y => w y • y) := by
  obtain ⟨l,hf,hm,hi⟩ := h
  refine ⟨fun x => (l (x,0)).1, (hf.image Prod.fst).subset ?_, ?_, ?_,
    Prod.fst '' range l, hf.image Prod.fst, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨l (x,0), mem_range_self _, rfl⟩
  · intro t
    have he : {x : X | (l (x,0)).1 = t} =
        (fun x : X => (x,(0 : Fin 2))) ⁻¹' {p | l p = (t,0)} := by
      ext x
      exact ⟨fun e => Prod.ext e (Subsingleton.elim _ _), fun e => congrArg Prod.fst e⟩
    rw [he]
    exact (hm _).preimage (measurable_id.prodMk measurable_const)
  · intro x y e
    exact congrArg Prod.fst (hi (a₁ := (x,0)) (a₂ := (y,0))
      (Prod.ext e (Subsingleton.elim _ _)))
  · intro x
    refine ⟨(l (x,1)).1, ⟨_, mem_range_self _, rfl⟩, ?_⟩
    rintro ⟨y, hy⟩
    have he : (y,(0 : Fin 2)) = (x,1) := hi (Prod.ext hy (Subsingleton.elim _ _))
    exact zero_ne_one (congrArg Prod.snd he)

/-- §2.1. Send the two copies to layers 2i and 2i+1, where i is the first
move which reaches the omitted set. Only finitely many iterates are used. -/
theorem doubling_of_cover [StandardBorelSpace X]
    (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (w : X → G) (hw : (range w).Finite) (hm : ∀ g, MeasurableSet {x | w x = g})
    (hi : Injective (fun x => w x • x)) (T : Set G) (hT : T.Finite)
    (hc : ∀ x : X, ∃ t ∈ T, t • x ∉ range (fun y => w y • y)) : Packs G X 2 1 := by
  let F := fun x => w x • x
  have hF : Measurable F := by
    intro S hS
    have e : F ⁻¹' S = ⋃ t ∈ range w, {x | w x = t} ∩ (fun x => t • x) ⁻¹' S := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨_,mem_range_self x,rfl,h⟩,
        by rintro ⟨t,_,ht,h⟩; simpa [F, ht] using h⟩
    rw [e]
    exact MeasurableSet.biUnion hw.countable fun t _ => (hm t).inter (hg t hS)
  let _ := hT.fintype
  let s := Fintype.card T
  let e : T ≃ Fin s := Fintype.equivFin T
  let t := fun j => (e.symm j).val
  let P := fun j (x : X) => t j • x ∉ range F
  have test (j) : MeasurableSet {x | P j x} :=
    (hF.measurableEmbedding hi).measurableSet_range.compl.preimage (hg (t j))
  have hit (x) : ∃ j, P j x := by
    obtain ⟨g,hg',h⟩ := hc x
    exact ⟨e ⟨g,hg'⟩, by simpa [P,t] using h⟩
  obtain ⟨c,hc',hmc⟩ := Doubling.first P test hit
  let k := fun p : Fin s × Fin 2 => 2 * p.1.val + p.2.val
  let tag := fun p : X × Fin 2 => (c p.1, p.2)
  have ht (i : Fin s × Fin 2) : MeasurableSet {p | tag p = i} := by
    have eq : {p | tag p = i} =
        Prod.fst ⁻¹' {x | c x = i.1} ∩ Prod.snd ⁻¹' {i.2} := by
      ext p
      simp [tag, Prod.ext_iff]
    rw [eq]
    exact ((hmc _).preimage measurable_fst).inter (measurable_snd (measurableSet_singleton _))
  choose v vf vm ve using Doubling.iterated w hw hm hF
  let g := fun (i : Fin s × Fin 2) (x : X) => v (k i) (t i.1 • x) * t i.1
  let l : Code G X 2 1 := fun p => (g (tag p) p.1, 0)
  refine ⟨l, ?_, ?_, ?_⟩
  · let A := fun i : Fin s × Fin 2 =>
      (fun a => (a * t i.1, (0 : Fin 1))) '' range (v (k i))
    have hf : (⋃ i, A i).Finite := finite_iUnion fun i => (vf _).image _
    refine hf.subset ?_
    rintro _ ⟨p, rfl⟩
    exact mem_iUnion.mpr ⟨tag p, _, mem_range_self (t (tag p).1 • p.1), rfl⟩
  · rintro ⟨a,b⟩
    obtain rfl : b = 0 := Subsingleton.elim _ _
    have mg (i) : MeasurableSet {p : X × Fin 2 | g i p.1 = a} := by
      simp only [g, ← eq_mul_inv_iff_mul_eq]
      exact (vm _ _).preimage ((hg _).comp measurable_fst)
    have eq : {p | l p = (a,0)} = ⋃ i, {p | tag p = i} ∩ {p | g i p.1 = a} := by
      ext p
      constructor
      · intro h
        exact mem_iUnion.mpr ⟨tag p, rfl, congrArg Prod.fst h⟩
      · intro h
        obtain ⟨i,hi,hg⟩ := mem_iUnion.mp h
        change tag p = i at hi
        subst i
        exact Prod.ext hg rfl
    rw [eq]
    exact MeasurableSet.iUnion fun i => (ht i).inter (mg i)
  · have out (p : X × Fin 2) : (dispatch l p).1 =
        F^[k (tag p)] (t (c p.1) • p.1) := by
      change (v _ _ * _) • _ = _
      rw [mul_smul,ve]
    intro p q he
    have hf := congrArg Prod.fst he
    rw [out,out] at hf
    obtain ⟨hl,heq⟩ := Doubling.layers hi (hc' p.1) (hc' q.1) hf
    change 2 * (c p.1).val + p.2.val = 2 * (c q.1).val + q.2.val at hl
    have htag : c p.1 = c q.1 := Fin.ext (by omega)
    rw [htag] at heq
    exact Prod.ext (MulAction.injective _ heq) (Fin.ext (by omega))

/-- §2.1. The finite translate criterion for a doubling. -/
theorem doubling_iff_cover [StandardBorelSpace X]
    (hg : ∀ g : G, Measurable (fun x : X => g • x)) :
    Packs G X 2 1 ↔
    ∃ w : X → G, (range w).Finite ∧ (∀ g, MeasurableSet {x | w x = g}) ∧
      Injective (fun x => w x • x) ∧
      ∃ T : Set G, T.Finite ∧ ∀ x : X, ∃ t ∈ T, t • x ∉ range (fun y => w y • y) := by
  refine ⟨cover_of_doubling, ?_⟩
  rintro ⟨w,hw,hm,hi,T,hT,hc⟩
  exact doubling_of_cover hg w hw hm hi T hT hc

/-- §2.1, compactness consequence. For a minimal action without a doubling,
every finite-move Borel self-injection has dense image. The space may itself
be an amplification equipped with the action permuting the tags. -/
theorem dense_range_of_no_doubling [StandardBorelSpace X] [TopologicalSpace X]
    [CompactSpace X] [ContinuousConstSMul G X]
    (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (minimal : ∀ x : X, Dense (range (fun g : G => g • x)))
    (hn : ¬ Packs G X 2 1) (w : X → G) (hw : (range w).Finite)
    (hm : ∀ g, MeasurableSet {x | w x = g})
    (hi : Injective (fun x => w x • x)) : Dense (range (fun x => w x • x)) := by
  let U := (closure (range (fun x => w x • x)))ᶜ
  have ho : IsOpen U := isClosed_closure.isOpen_compl
  intro z
  by_contra hz
  have hu : U.Nonempty := ⟨z,hz⟩
  let V := fun g : G => (fun x : X => g • x) ⁻¹' U
  have hc : univ ⊆ ⋃ g, V g := by
    intro x _
    obtain ⟨y,⟨g,rfl⟩,hy⟩ := (minimal x).exists_mem_open ho hu
    exact mem_iUnion.mpr ⟨g,hy⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover V
    (fun g => ho.preimage (continuous_const_smul g)) hc
  apply hn
  refine doubling_of_cover hg w hw hm hi T T.finite_toSet ?_
  intro x
  obtain ⟨g,hg',h⟩ := mem_iUnion₂.mp (hT (mem_univ x))
  exact ⟨g,hg',fun he => h (subset_closure he)⟩

end Paper7
