import RandomFinitePartitions.Parameters
import RandomFinitePartitions.MetricBounds
import RandomFinitePartitions.Quantitative
import RandomFinitePartitions.ExampleFive

/-! Statements with the domain restrictions and positive indices of §§2–5. -/
open OccasionalBounds Set MeasureTheory
open scoped Classical unitInterval
noncomputable section
namespace RandomFinitePartitions.Printed
open Fixed
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}

/-- Lemma 1, including the free parameter. A singleton gives the ordinary form. -/
theorem lemma1 (_ne : Nonempty X) {A : Type} [MeasurableSpace A] [StandardBorelSpace A]
    {B : Geometry E} (_u : UniformBalls B)
    (p : A → Kernel E) (m : Measurable fun z : A × X × X => (p z.1).p z.2.1 z.2.2)
    (r : ℕ) (_hr : 0 < r) {η : ℝ} (e : 0 < η) :
    ∃ J : Random E (A × I),
      (∀ a x y, y ∈ B.W r x → volume.real {u | (a,u) ∈ J.cut x y} ≤
        phi ((p a).defect x y) + η) ∧
      (∀ a x, ∃ F : Set X, F.Finite ∧ ∀ u y, (J.part (a,u)).r x y → y ∈ F) ∧
      ∀ a x, ∃ n, ∀ u v, (∀ i < n, Coupling.Coins.bit u i = Coupling.Coins.bit v i) →
        ∀ y, (J.part (a,u)).r x y ↔ (J.part (a,v)).r x y :=
  Results.family B p m r e

theorem theoremB [Nonempty X] {B : Geometry E} (_u : UniformBalls B) (a : UAmenable B)
    (r S D : ℕ) (hr : 0 < r) (_hs : 0 < S) (_hd : 0 < D) :
    opt (BorelRows B r S) = opt (Rows B r S univ) ∧
    opt (Rows B r S univ) = sSup (values (Rows B r S)) ∧
    opt (GlobalParts B r D) = sSup (values (LocalParts B r D)) :=
  Results.theoremB B r S D hr a

theorem corollary2 [Nonempty X] {B : Geometry E} {R : X → X → Prop} (g : GraphBalls B R) :
    (⨅ S, opt (BorelRows B 1 S)) = 0 ↔
      StrictEdges E R ∧ (⨅ S, opt (Rows B 1 S univ)) = 0 := by
  rw [← Results.uniformInf, ← Results.propertyInf]
  exact Results.corollary2 g

/-- §3.1. Sum the defects of the given rows on a path, with no Borel hypothesis. -/
theorem propertyAtRadius (_ne : Nonempty X) {B : Geometry E} {R : X → X → Prop} (g : GraphBalls B R)
    (a : PropertyA B) (r : ℕ) : (⨅ S, opt (Rows B r S univ)) = 0 := by
  have existsRow (s : ℕ) : ∃ t, Rows B r s univ t :=
    ⟨2,Fixed.restrict B r s univ 2 (dirac B r s)⟩
  have lo (s : ℕ) : 0 ≤ opt (Rows B r s univ) :=
    nonneg (fun _ h => h.1) (existsRow s).choose_spec
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (le_ciInf lo)
  let δ := ε / ((r:ℝ)+1)
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨S,t,ht,_,p,row,edge⟩ := a δ pos
  have summ (x y : X) : Summable fun z => |p x z - p y z| := by
    apply summable_of_hasFiniteSupport
    apply ((B.finite S x).union (B.finite S y)).subset
    intro z hz
    by_contra bad
    rcases not_or.mp bad with ⟨hx,hy⟩
    apply hz
    simp only [(row x trivial).2.1 z hx,(row y trivial).2.1 z hy,sub_self,abs_zero]
  have tri (x y z : X) : Fixed.dist (p x) (p z) ≤ Fixed.dist (p x) (p y) + Fixed.dist (p y) (p z) := by
    unfold Fixed.dist
    rw [← (summ x y).tsum_add (summ y z)]
    exact (summ x z).tsum_le_tsum (fun _ => abs_sub_le _ _ _) ((summ x y).add (summ y z))
  have path := g.extend (d := fun x y => Fixed.dist (p x) (p y))
    (fun x => by simp [Fixed.dist]) tri pos
    (fun x y h => (edge x trivial y trivial (g.edge x y h)).trans ht.le) r
  have h : Rows B r S univ (r * δ) :=
    ⟨by positivity,p,row,fun x _ y _ => path x y⟩
  have b : BddBelow (Set.range fun s => opt (Rows B r s univ)) :=
    ⟨0,by rintro _ ⟨s,rfl⟩; exact lo s⟩
  refine (ciInf_le b S).trans ((below (fun _ a => a.1) h).trans ?_)
  have k : δ * ((r:ℝ)+1) = ε := div_mul_cancel₀ ε (by positivity)
  linarith

theorem proposition3 (_ne : Nonempty X) {B : Geometry E} (u : UniformBalls B) (r S D : ℕ)
    (_hr : 0 < r) (_hs : 0 < S) (_hd : 0 < D) :
    opt (BorelRows B r D) ≤ 2 * opt (GlobalParts B r D) ∧
    opt (GlobalParts B r (2*S)) ≤ phi (opt (BorelRows B r S)) ∧
    opt (UniformLists B r (2*S)) ≤ phi (opt (BorelRows B r S)) := by
  obtain ⟨first,mid,last⟩ := Results.proposition3 u r S D
  exact ⟨first,mid.trans last,last⟩

theorem proposition4 (_ne : Nonempty X) (h : CountableBorel E) : Amenable E ↔ FreeStages E := by
  obtain ⟨B,_⟩ := Results.chooseGeometry h
  exact Results.proposition4 B

theorem theoremC (_ne : Nonempty X) (_h : CountableBorel E) {B : Geometry E} (_u : UniformBalls B) :
    (JoinedStages E ↔ Amenable E ∧ AllBounds E) ∧
    ((Amenable E ∧ AllBounds E) ↔ OneBound B) :=
  Results.theoremC B

open Example Paper10 in
theorem example5 :
    (actionGraph S V).IsAcyclic ∧ (∀ x, {y | R x y}.ncard = 4) ∧
    (∀ n : ℕ, 0 < n → sSup (values (LocalParts B 1 (2^(n+1)))) ≤ 1 / 2^n ∧
      1/2 ≤ opt (GlobalParts B 1 (2^(n+1)))) ∧
    ∃ J : ℕ → Rooted.Ω V → OccasionalBounds.Part V,
      (∀ n x y, Measurable fun s => (J n s).r x y) ∧
      (∀ n m, n ≤ m → ∀ s x y, (J n s).r x y → (J m s).r x y) ∧
      (∀ n s x y, (J n s).r x y → y ∈ B.W (2^(n+1)) x) ∧
      ∀ n x y, R x y → (Rooted.law V).real {s | ¬ (J n s).r x y} = 1/2^n := by
  obtain ⟨a,b,c,d⟩ := Example.example5
  exact ⟨a,b,fun n _ => c n,d⟩

end RandomFinitePartitions.Printed
