import LampDimension.HorizontalLabels

/-! # §4.3. A Borel partition into finite blocks, at most two per horizontal box
The component bound follows from the finite fibers of the common label,
so there is no need to enumerate paths in the Borel graph. -/
noncomputable section
open Finset LampSpeed.Phase
open scoped Classical
namespace LampDimension.Horizontal
open Bernoulli

variable {X : Type} [MulAction W X] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableConstSMul W X]

omit [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul W X] in
private theorem count_two {m R : ℕ} (b : X → Finset X) (c : X → Bool)
    (same : ∀ x y, Near m (R+R) x y → c x = c y → b x = b y) (x : X) :
    ((fun g : W => b (g • x)) '' (box m R : Set W)).encard ≤ ↑(2:ℕ) := by
  let S := (fun g : W => b (g • x)) '' (box m R : Set W)
  have ex (u : Finset X) : ∃ g : W, u ∈ S → g ∈ box m R ∧ b (g • x) = u := by
    rcases em (u ∈ S) with ⟨g,h,e⟩|out
    · exact ⟨g,fun _ => ⟨h,e⟩⟩
    exact ⟨1,fun p => (out p).elim⟩
  choose g h using ex
  let color (u) := c (g u • x)
  have inj : Set.InjOn color S := by
    intro u hu v hv eq
    obtain ⟨i,e⟩ := h u hu
    obtain ⟨j,f⟩ := h v hv
    have a : Near m R x (g u • x) := ⟨_,i,rfl⟩
    have d : Near m R x (g v • x) := ⟨_,j,rfl⟩
    exact e.symm.trans ((same _ _ (chain (back a) d) eq).trans f)
  have maps : Set.MapsTo color S Set.univ := fun _ _ => trivial
  exact (Set.encard_le_encard_of_injOn maps inj).trans (by rw [Set.encard_univ];simp)

theorem blocks (m R : ℕ) :
    ∃ b : X → Finset X, Local.Listed b ∧ (∀ x, x ∈ b x) ∧
      (∀ x y, y ∈ b x → b y = b x) ∧
      ∀ x, ((fun g : W => b (g • x)) '' (box m R : Set W)).encard ≤ ↑(2:ℕ) := by
  obtain ⟨L⟩ := plan (X := X) m (R+R)
  obtain ⟨t⟩ := L.tone
  obtain ⟨f,borel,near,same⟩ := t.labels
  have fin (x : X) : {y | f x = f y}.Finite := by
    let n := Plan.Tone.radius (R+R) (f x).2.1
    exact ((box m (n+n)).finite_toSet.image (fun g : W => g • x)).subset fun y h =>
      near x y h
  let b (x) := (fin x).toFinset
  have test (x y) : y ∈ b x ↔ f x = f y := (fin x).mem_toFinset
  have cell {x y} (e : f x = f y) : b x = b y := by
    ext u
    rw [test,test,e]
  refine ⟨b,?_,fun x => (test _ _).mpr rfl,fun x y h => (cell ((test x y).mp h)).symm,
    count_two b (fun x => (f x).1) (fun x y e a => cell (same x y e a))⟩
  obtain ⟨a,onto⟩ := exists_surjective_nat W
  refine ⟨fun n x => a n • x,fun _ => measurable_const_smul _,fun n => ?_,fun x y h => ?_⟩
  · simp_rw [test]
    exact borel.eq (borel.comp (measurable_const_smul _))
  obtain ⟨g,_,e⟩ := near x y ((test _ _).mp h)
  obtain ⟨n,rfl⟩ := onto g
  exact ⟨n,e⟩

end LampDimension.Horizontal
