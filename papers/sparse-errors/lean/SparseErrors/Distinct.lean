import SparseErrors.Successive

/-! # §2. From site colors to the failure probability of the original test -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Experiment
variable {P : Type} [Fintype P] [Nonempty P] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- Labels indexed by distinct sites, read by a tuple indexed by the moves. -/
def site (R : Finset G) (x : X) (a : ↥R) : ↥(R.image (· • x)) :=
  ⟨a.val • x,Finset.mem_image_of_mem _ a.prop⟩

def initial (R : Finset G) (F : X → (↥R → P) → Prop) (x : X) :=
  mean fun l : ↥(R.image (· • x)) → P => bit (F x (l ∘ site R x))

variable [StandardBorelSpace X] [MeasurableConstSMul G X]

theorem colors (R : Finset G) (one : 1 ∈ R) :
    ∃ u : X → Fin (R * R⁻¹).card, Measurable u ∧
      ∀ x, ∀ a b : ↥R, u (a.val • x) = u (b.val • x) → a.val • x = b.val • x := by
  obtain ⟨c,m,b,h⟩ := Priority.site_coloring (X := X) R one
  let u (x : X) : Fin (R * R⁻¹).card := ⟨c x,b x⟩
  have m' : Measurable u := by
    let a : Fin (R * R⁻¹).card := ⟨0,Finset.card_pos.mpr
      ⟨_,Finset.mem_mul.mpr ⟨1,one,_,Finset.mem_inv.mpr ⟨1,one,rfl⟩,rfl⟩⟩⟩
    let f (i : ℕ) := if h : i < (R * R⁻¹).card then (⟨i,h⟩ : Fin (R * R⁻¹).card) else a
    have eq : u = f ∘ c := by
      funext x
      simp [u,f,b x]
    rw [eq]
    exact (measurable_of_countable f).comp m
  exact ⟨u,m',fun x a d t => h x a d (congrArg Fin.val t)⟩

omit [StandardBorelSpace X] [Nonempty P] in
theorem test_measurable {R : Finset G} {F : X → (↥R → P) → Prop}
    (mf : ∀ l, Measurable fun x => F x l)
    (v : X → P) (mv : Measurable v) :
    Measurable fun x => F x (fun g => v (g.val • x)) := by
  have e : (fun x => F x (fun g => v (g.val • x))) =
      fun x => ∃ l : ↥R → P, F x l ∧ ∀ g : ↥R, v (g.val • x) = l g := by
    funext x
    apply propext
    constructor
    · exact fun h => ⟨_,h,fun _ => rfl⟩
    · rintro ⟨l,h,t⟩
      rwa [funext t]
  rw [e]
  exact Measurable.exists fun l => (mf l).and (Measurable.forall fun g : ↥R =>
    (mv.comp (measurable_const_smul g.val)).eq measurable_const)

omit [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
    [MeasurableSpace P] [MeasurableSingletonClass P] in
theorem independent_sites {R : Finset G} {b : ℕ} {u : X → Fin b}
    (uniq : ∀ x, ∀ a d : ↥R, u (a.val • x) = u (d.val • x) → a.val • x = d.val • x)
    (F : X → (↥R → P) → Prop) (x : X) :
    mean (fun w : Fin b → P => bit (F x (fun a => w (u (a.val • x))))) = initial R F x := by
  let i := fun z : ↥(R.image (· • x)) => u z.val
  have inj : Function.Injective i := by
    rintro ⟨y,hy⟩ ⟨z,hz⟩ eq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
    exact Subtype.ext (uniq x ⟨_,ha⟩ ⟨_,hd⟩ eq)
  exact restrict i inj (fun l => bit (F x (l ∘ site R x)))

end Experiment
end SparseErrors
