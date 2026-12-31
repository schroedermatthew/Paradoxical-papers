import Paper9.TowerEmpirical
import Paper9.CutCompose

/-! §7.2. At each center, match the active rows injectively to
target rows. The output row retains the information needed to
recover the center even when several group elements act alike. -/

open Set Topology Filter
open scoped Classical
namespace Paper9.Tower
open Absorb Cut
variable {G X : Type} [Group G] [MulAction G X] {F : Finset G}

abbrev Src (F : Finset G) := F × Fin (F.card + 1)
abbrev Dst (F : Finset G) := F × Fin F.card

omit [Group G] in
lemma local_rows (ne : F.Nonempty) (S T : Set G) :
    ∃ f : Src F → Dst F, S ⊆ ↑F → T ⊆ ↑F → S.ncard < T.ncard →
      (∀ i, i.1.val ∈ S → (f i).1.val ∈ T) ∧
      InjOn f {i | i.1.val ∈ S} := by
  obtain ⟨g,hg⟩ := ne
  let w : Dst F := (⟨g,hg⟩,⟨0,Finset.card_pos.mpr ⟨g,hg⟩⟩)
  by_cases q : S ⊆ ↑F ∧ T ⊆ ↑F ∧ S.ncard < T.ncard
  · obtain ⟨s,t,lt⟩ := q
    let : Finite S := (F.finite_toSet.subset s).to_subtype
    let : Finite T := (F.finite_toSet.subset t).to_subtype
    have k : S.ncard ≤ F.card := by
      simpa using ncard_le_ncard s F.finite_toSet
    obtain ⟨e⟩ := embedding_card (S × Fin (F.card+1)) (T × Fin F.card) (by
      simp only [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_fin,Nat.mul_add,Nat.mul_one]
      exact (Nat.add_le_add_left k _).trans (by
        simpa only [Nat.succ_mul] using Nat.mul_le_mul_right F.card lt))
    let u (i : Src F) (h : i.1.val ∈ S) : S × Fin (F.card+1) := (⟨_,h⟩,i.2)
    let v (j : T × Fin F.card) : Dst F := (⟨_,t j.1.property⟩,j.2)
    have iv : Function.Injective v := fun _ _ h =>
      Prod.ext (Subtype.ext (congrArg (fun j : Dst F => j.1.val) h)) (congrArg (fun p : Dst F => p.2) h)
    refine ⟨fun i => if h : i.1.val ∈ S then v (e (u i h)) else w,fun _ _ _ => ⟨?_,?_⟩⟩
    · intro i h
      simp only [dite_eq_left h]
      exact (e (u i h)).1.property
    intro i hi j hj h
    simp only [dite_eq_left (show i.1.val ∈ S from hi),dite_eq_left (show j.1.val ∈ S from hj)] at h
    have eq := e.injective (iv h)
    exact Prod.ext (Subtype.ext (congrArg (fun z => z.1.val) eq)) (congrArg (fun p : S × Fin (F.card+1) => p.2) eq)
  exact ⟨fun _ => w,fun s t l => (q ⟨s,t,l⟩).elim⟩

variable [MetricSpace X] [ContinuousConstSMul G X] {A B : Set X}

lemma hits_lc (F : Finset G) (a : IsClopen A) :
    IsLocallyConstant (fun x => hits F x A) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ev : ∀ᶠ z in 𝓝 x, ∀ i ∈ (F : Set G), i • z ∈ A ↔ i • x ∈ A :=
    F.finite_toSet.eventually_all.mpr fun i _ =>
      (continuous_const_smul i).continuousAt.eventually (near_mem a (i • x))
  filter_upwards [ev] with z h
  ext i
  exact and_congr_right (fun m => h i m)

lemma window_pack (ne : F.Nonempty) (a : IsClopen A) (b : IsClopen B)
    (lt : ∀ x, (hits F x A).ncard < (hits F x B).ncard) :
    Nonempty (Packing G A B (Src F) (Dst F)) := by
  choose f spec using local_rows ne
  let c (i : Src F) (x : X) := i.1.val⁻¹ • x
  let r (z : X) := f (hits F z A) (hits F z B)
  have ok (z : X) := spec (hits F z A) (hits F z B) inter_subset_left inter_subset_left (lt z)
  let step (i : Src F) (x : X) : G × Dst F :=
    let j := r (c i x) i
    (j.1.val * i.1.val⁻¹,j)
  have mv (i x) : (step i x).1 • x = (step i x).2.1.val • c i x := mul_smul _ _ _
  have src (i : Src F) (x : X) (h : x ∈ A) : i.1.val ∈ hits F (c i x) A :=
    ⟨i.1.property,by change i.1.val • i.1.val⁻¹ • x ∈ A; rwa [smul_inv_smul]⟩
  refine ⟨⟨step,?_,?_,?_⟩⟩
  · intro i
    have co : Continuous (c i) := continuous_const_smul _
    exact (((hits_lc F a).comp_continuous co).comp₂ ((hits_lc F b).comp_continuous co)
      (fun s t => ((f s t i).1.val * i.1.val⁻¹,f s t i)))
  · intro i x hx
    rw [mv]
    exact ((ok _).1 i (src _ _ hx)).2
  intro i j x y hx hy d m
  rw [mv,mv,d] at m
  have e : c i x = c j y := MulAction.injective _ m
  have s := src j y hy
  rw [← e] at s
  change r (c i x) i = r (c j y) j at d
  rw [← e] at d
  have eq : i = j := (ok _).2 (src _ _ hx) s d
  subst j
  exact ⟨rfl,MulAction.injective _ e⟩

end Paper9.Tower
