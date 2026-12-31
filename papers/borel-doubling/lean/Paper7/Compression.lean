import Paper7.Lists

/-! # Paper 7, §10.2. From stabilizing lists to a finite Borel compression -/

open Function Set Filter Classical
namespace Paper7.Lists

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

def Allowed (S : Finset G) (x y : X) := ∃ g ∈ S, g • x = y

/-- The group element realizing a step may have several names. Read the
finite list in order and take the first one that gives the prescribed point. -/
theorem first_move [MeasurableEq X]
    (hg : ∀ g : G, Measurable (fun x : X => g • x)) {S : Finset G}
    {f : X → X} (hf : Measurable f) (step : ∀ x, Allowed S x (f x)) :
    ∃ w : X → G, (range w).Finite ∧ (∀ g, MeasurableSet {x | w x = g}) ∧
      (∀ x, w x ∈ S) ∧ ∀ x, w x • x = f x := by
  let e := (Fintype.equivFin S).symm
  let hit := fun (x : X) => Finset.univ.filter fun i => (e i).val • x = f x
  have hn (x) : (hit x).Nonempty := by
    obtain ⟨g,hg,h⟩ := step x
    exact ⟨e.symm ⟨g,hg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩⟩
  let a := fun x => (hit x).min' (hn x)
  have ha x : (e (a x)).val • x = f x :=
    (Finset.mem_filter.mp ((hit x).min'_mem (hn x))).2
  let w := fun x => (e (a x)).val
  refine ⟨w,S.finite_toSet.subset ?_,?_,fun x => (e (a x)).property,ha⟩
  · rintro _ ⟨x,rfl⟩
    exact (e (a x)).property
  · intro g
    have he : {x | w x = g} = ⋃ i, ⋃ (_ : (e i).val = g),
        {x | (e i).val • x = f x} ∩ ⋂ j, ⋂ (_ : j < i), {x | (e j).val • x = f x}ᶜ := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
      constructor
      · intro hx
        refine ⟨a x,hx,ha x,fun j hj h => ?_⟩
        exact hj.not_ge (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      · rintro ⟨i,hi,hx,hl⟩
        have eq : a x = i := le_antisymm
          (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))
          (le_of_not_gt fun h => hl _ h (ha x))
        exact (congrArg (fun j => (e j).val) eq).trans hi
    rw [he]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      (measurableSet_eq_fun (hg _) hf).inter (MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => (measurableSet_eq_fun (hg _) hf).compl)

/-- Each ray has an omitted initial point in the orbit of each of its terms. -/
theorem Rays.omits {S : Finset G} (r : Rays (Allowed (X := X) S)) (x : X) :
    ∃ g : G, g • x ∉ range r.next := by
  obtain ⟨y,⟨hy,hx⟩,_⟩ := r.root x
  have step (k : ℕ) : ∃ g : G, g • r.next^[k] y = y := by
    induction k with
    | zero => exact ⟨1,one_smul G y⟩
    | succ k ih =>
      obtain ⟨g,hg⟩ := ih
      obtain ⟨u,_,hu⟩ := r.step (r.next^[k] y)
      exact ⟨g*u⁻¹,by rw [iterate_succ_apply',← hu,mul_smul,inv_smul_smul,hg]⟩
  obtain ⟨g,hg⟩ := step (r.height x)
  rw [hx] at hg
  exact ⟨g,hg.symm ▸ hy⟩

/-- (4) implies (1), retaining the original finite set of allowed steps. -/
theorem compression [StandardBorelSpace X] (hg : ∀ g : G, Measurable (fun x : X => g • x))
    {S : Finset G} (b : ∀ k, Block (Allowed (X := X) S) k) (hs : Stable b) (hb : Bounded b) :
    ∃ w : X → G, (range w).Finite ∧ (∀ g, MeasurableSet {x | w x = g}) ∧
      (∀ x, w x ∈ S) ∧ Injective (fun x => w x • x) ∧
      ∀ x, ∃ g : G, g • x ∉ range (fun y => w y • y) := by
  obtain ⟨r⟩ := rays_iff_lists.mpr ⟨b,hs,hb⟩
  obtain ⟨w,hf,hm,hw,he⟩ := first_move hg r.borel r.step
  refine ⟨w,hf,hm,hw,?_⟩
  rw [show (fun x => w x • x) = r.next from funext he]
  exact ⟨r.inj,r.omits⟩

end Paper7.Lists
