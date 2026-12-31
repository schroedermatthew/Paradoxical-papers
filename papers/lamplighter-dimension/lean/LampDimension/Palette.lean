import LampDimension.Lists
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-! # §2. Separation of the blocks and a countable list of label vectors -/

noncomputable section
open scoped Classical
open Set
namespace LampDimension.Local

variable {X L : Type} [MeasurableSpace X]

/-- Tags distinguish all labels in each support and each block. The
minimum tag of a block gives its processing stage. -/
structure Palette (U B : X → Finset X) where
  tag : X → ℕ
  mt : Measurable tag
  onSupport : ∀ x, InjOn tag ↑(U x)
  onBlock : ∀ x, InjOn tag ↑(B x)
  hue : X → ℕ
  mh : Measurable hue
  same : ∀ x y, y ∈ B x → hue y = hue x
  separate : ∀ x y z, y ∈ U x → z ∈ U x → hue y = hue z → B y = B z

variable {U V B : X → Finset X}

theorem palette [StandardBorelSpace X] (hU : Listed U) (hV : Listed V) (hB : Listed B)
    (rev : ∀ x y, y ∈ U x ↔ x ∈ V y) (owns : ∀ x, x ∈ B x)
    (same : ∀ x y, y ∈ B x → B y = B x) : Nonempty (Palette U B) := by
  obtain ⟨c,m,sep⟩ := (hB.union (((hB.biUnion hV).biUnion hU).biUnion hB)).separate
  have across {x y z a b : X} (hy : y ∈ U x) (hz : z ∈ U x)
      (ha : a ∈ B y) (hb : b ∈ B z) (e : c a = c b) : a = b := by
    have m' : z ∈ B b := (same z b hb).symm ▸ owns z
    exact sep b a (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,
      Finset.mem_biUnion.mpr ⟨x,Finset.mem_biUnion.mpr
        ⟨z,m',(rev x z).mp hz⟩,hy⟩,ha⟩)) e
  let p (x : X) (n : ℕ) := ∃ y ∈ B x, c y = n
  have ex (x) : ∃ n, p x n := ⟨_,x,owns x,rfl⟩
  let h (x) := Nat.find (ex x)
  have test (n) : MeasurableSet {x | p x n} :=
    (hB.some measurable_id (fun _ y => c y = n)
      (fun _ a => (m.comp a).eq measurable_const)).setOf
  have constant (x y) (e : B y = B x) : h y = h x := by
    apply le_antisymm
    · apply Nat.find_min'
      have q : p x (h x) := Nat.find_spec (ex x)
      simpa only [p,e] using q
    apply Nat.find_min'
    have q : p y (h y) := Nat.find_spec (ex y)
    simpa only [p,e] using q
  refine ⟨⟨c,m,fun _ a ha b hb => across ha hb (owns a) (owns b),?_,h,
    Measurable.find (f := fun n _ => n) (p := fun n x => p x n)
      (fun _ => measurable_const) test ex,fun x y e => constant x y (same x y e),?_⟩⟩
  · intro x a ha b hb e
    have hab : a ∈ B b := by rw [same x b hb]; exact ha
    exact sep b a (Finset.mem_union_left _ hab) e
  intro x y z hy hz eq
  obtain ⟨a,ha,ea⟩ : p y (h y) := Nat.find_spec (ex y)
  obtain ⟨b,hb,eb⟩ : p z (h z) := Nat.find_spec (ex z)
  have e := across hy hz ha hb (ea.trans (eq.trans eb.symm))
  subst b
  exact (same y a ha).symm.trans (same z a hb)

variable [Fintype L] [Nonempty L] [MeasurableSpace L]

/-- One countable list suffices for all finite vectors on finite sets
where c is injective, regardless of the size of the sets. -/
theorem vectors {c : X → ℕ} (m : Measurable c) :
    ∃ v : ℕ → X → L, (∀ n, Measurable (v n)) ∧
      ∀ S : Finset X, InjOn c ↑S → ∀ f : X → L, ∃ n, EqOn (v n) f ↑S := by
  let d := Classical.arbitrary L
  let E := (n : ℕ) × (Fin n → L)
  let : Nonempty E := ⟨⟨0,fun _ => d⟩⟩
  obtain ⟨e,onto⟩ := exists_surjective_nat E
  let read (p : E) (j : ℕ) := if h : j < p.1 then p.2 ⟨j,h⟩ else d
  refine ⟨fun n => read (e n) ∘ c,fun _ => (measurable_of_countable _).comp m,?_⟩
  intro S inj f
  obtain ⟨n,bound⟩ := Finset.exists_nat_subset_range (S.image c)
  let t (j : Fin n) := if h : ∃ x ∈ S, c x = j.val then f h.choose else d
  obtain ⟨i,ei⟩ := onto ⟨n,t⟩
  refine ⟨i,?_⟩
  intro x hx
  have b : c x < n := Finset.mem_range.mp (bound (Finset.mem_image_of_mem c hx))
  have h : ∃ y ∈ S, c y = c x := ⟨x,hx,rfl⟩
  simp only [Function.comp_apply,ei,read,dite_eq_left b,t,dite_eq_left h]
  exact congrArg f (inj h.choose_spec.1 hx h.choose_spec.2)

end LampDimension.Local
