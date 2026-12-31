import Mathlib.Topology.Separation.Hausdorff
import Paper7.OrderSites
import Paper7.Doubling

/-! # Paper 7, §10.1. Omitted points and Borel descent to the seeds -/

noncomputable section
open Classical Set Function
namespace Paper7.Ordering
open Pairing

variable {G X I : Type} [Group G] [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
  [Fintype I] {r : ℕ}

theorem sites_of_omissions (s : I → G)
    (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x))
    (f : X → X) (hf : Measurable f) (hi : Injective f)
    (hb : ∀ x, Steps (Generator s) r x (f x))
    (ho : ∀ x, ∃ g : G, g • x ∉ range f) :
    Nonempty (Sites (Option I) X (Generator s) r) := by
  let D := (range f)ᶜ
  let U := ⋃ n, f^[n] '' D
  have hd : MeasurableSet D := (hf.measurableEmbedding hi).measurableSet_range.compl
  have hu : MeasurableSet U := MeasurableSet.iUnion fun n =>
    ((hf.iterate n).measurableEmbedding (hi.iterate n)).measurableSet_image' hd
  have enter (x) : ∃ n, ∃ l : List I, l.length = n ∧ (l.map s).prod • x ∈ U := by
    obtain ⟨g,hg'⟩ := ho x
    obtain ⟨l,rfl⟩ := hgen g
    exact ⟨_,l,rfl,mem_iUnion.mpr ⟨0,_,hg',rfl⟩⟩
  let d := fun x => Nat.find (enter x)
  have hm : Measurable d := by
    apply measurable_find
    intro n
    have e : {x | ∃ l : List I, l.length = n ∧ (l.map s).prod • x ∈ U} =
        ⋃ l : List I, ⋃ (_ : l.length = n), {x | (l.map s).prod • x ∈ U} := by
      ext; simp
    rw [e]
    exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => hu.preimage (hg _)
  let g := moves (pad s) (X := X)
  let P := fun x i => x ∈ U ∨ d (g i x) < d x
  have mp (i) : MeasurableSet {x | P x i} :=
    hu.union (measurableSet_lt (hm.comp (hg (pad s i))) hm)
  have ep (x) : ∃ i, P x i := by
    by_cases hx : x ∈ U
    · exact ⟨none,Or.inl hx⟩
    obtain ⟨l,hl,he⟩ := Nat.find_spec (enter x)
    change l.length = d x at hl
    cases l using List.reverseRecOn with
    | nil => exact (hx (by simpa using he)).elim
    | append_singleton l j =>
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      simp only [List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,
        List.prod_nil,mul_one,mul_smul] at he
      have less : d (s j • x) ≤ l.length := Nat.find_min' (enter _) ⟨l,rfl,he⟩
      exact ⟨some j,Or.inr (less.trans_lt (by omega))⟩
  obtain ⟨a,ha,ha'⟩ := finite_choice P mp ep
  have maps : MapsTo f U U := by
    intro x hx
    obtain ⟨n,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1,y,hy,iterate_succ_apply' _ _ _⟩
  let height := fun x => if h : x ∈ U then (mem_iUnion.mp h).choose else 0
  have depth (x) (hx : x ∈ U) : ∃ y ∈ D, f^[height x] y = x := by
    rw [show height x = (mem_iUnion.mp hx).choose by simp [height,hx]]
    exact (mem_iUnion.mp hx).choose_spec
  refine ⟨⟨g,fun i => hg (pad s i),fun i => hg (pad s i)⁻¹,?_,a,ha,U,hu,d,
    fun x hx => (ha' x).resolve_left hx,f,hf,maps,hi.injOn,fun x _ => hb x,height,?_⟩⟩
  · rintro (_|i) x
    · change Steps _ _ _ ((1 : G) • x)
      rw [one_smul]
      exact (Steps.stay _).weaken (by decide)
    · exact .edge ⟨i,rfl⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := depth x hx
    obtain ⟨z,hz,hz'⟩ := depth (f x) (maps hx)
    have eq : f^[height x+1] y = f^[height (f x)] z := by
      rw [iterate_succ_apply',he,hz']
    have := (Doubling.layers hi hy hz eq).1
    omega

end Paper7.Ordering
