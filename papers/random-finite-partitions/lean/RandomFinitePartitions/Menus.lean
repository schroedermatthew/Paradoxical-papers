import RandomFinitePartitions.Optima

/-! # §3. Use a countable product of laws on finite partitions

A finite law is recorded by a random equivalence relation with measurable
pair events. Only its restriction to the specified finite set is tested.
The countable product gives one coordinate for each possible finite problem.
-/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Fixed
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}

def LocalParts (B : Geometry E) (r D : ℕ) (Y : Set X) (t : ℝ) :=
  0 ≤ t ∧ ∃ (a : Source) (P : a.Ω → Setoid X),
    (∀ x y, Measurable fun ω => P ω x y) ∧
    (∀ ω, ∀ x ∈ Y, ∀ y ∈ Y, P ω x y → y ∈ B.W D x) ∧
    (∀ x ∈ Y, ∀ y ∈ Y, y ∈ B.W r x → a.μ.real {ω | ¬ P ω x y} ≤ t)

def GlobalParts (B : Geometry E) (r D : ℕ) (t : ℝ) :=
  0 ≤ t ∧ ∃ (a : Source) (J : Random E a.Ω),
    (∀ ω x y, (J.part ω).r x y → y ∈ B.W D x) ∧
    (∀ x y, y ∈ B.W r x → J.sep a.μ x y ≤ t)

def Menu (t : ℝ) (c : Code) (a : Source) (P : a.Ω → Setoid ℕ) :=
  (∀ ω i j, (i,i) ∈ c.1 → (j,j) ∈ c.1 → P ω i j → (i,j) ∈ c.2) ∧
  ∀ i j, (i,j) ∈ c.1 → a.μ.real {ω | ¬ P ω i j} ≤ t

variable (L : Listing E) (J : Random E Ω) (B : Geometry E) (r D : ℕ)

theorem local_menu (s : Ω × X) {t : ℝ}
    (h : LocalParts B r D {x | (J.part s.1).r s.2 x} t) :
    ∃ (a : Source) (P : a.Ω → Setoid ℕ),
      (∀ i j, Measurable fun ω => P ω i j) ∧ Menu t (code L J B r D s) a P := by
  obtain ⟨_,a,M,m,d,e⟩ := h
  let z := L.atIndex s.2
  refine ⟨a,fun ω => Setoid.comap z (M ω),fun i j => m _ _,?_,?_⟩
  · intro ω i j hi hj same
    obtain ⟨u,_,x,_,_⟩ := (mem_shape L J B r true s i i).mp hi
    obtain ⟨v,_,y,_,_⟩ := (mem_shape L J B r true s j j).mp hj
    exact (mem_shape L J B D false s i j).mpr ⟨u,v,x,d ω _ x _ y same,fun h => by contradiction⟩
  · intro i j hij
    obtain ⟨_,_,x,w,y⟩ := (mem_shape L J B r true s i j).mp hij
    exact e _ x _ (y rfl) w

def book (b : Code → Source) : Source where
  Ω := ∀ c, (b c).Ω
  μ := Measure.infinitePi fun c => (b c).μ

theorem menus {B : Geometry E} {r D : ℕ} (L : Listing E) (J : Random E Ω) {t : ℝ}
    (h : ∀ Y : Set X, Y.Finite → Y.Nonempty → LocalParts B r D Y t) :
    ∃ (b : Source) (P : Code → b.Ω → Setoid ℕ),
      (∀ c i j, Measurable fun ω => P c ω i j) ∧
      ∀ s, Menu t (code L J B r D s) b (P (code L J B r D s)) := by
  have entry (c : Code) : ∃ (b : Source) (P : b.Ω → Setoid ℕ),
      (∀ i j, Measurable fun ω => P ω i j) ∧ (c ∈ range (code L J B r D) → Menu t c b P) := by
    by_cases v : c ∈ range (code L J B r D)
    · obtain ⟨s,rfl⟩ := v
      obtain ⟨a,P,m,e⟩ := local_menu L J B r D s
        (h _ ((J.part s.1).fin s.2) ⟨s.2,(J.part s.1).refl s.2⟩)
      exact ⟨a,P,m,fun _ => e⟩
    let z : Source := { Ω := Unit, μ := Measure.dirac () }
    exact ⟨z,fun _ => ⊥,fun _ _ => measurable_const,fun e => (v e).elim⟩
  choose b P m sol using entry
  let get (c) (ω : (book b).Ω) : (b c).Ω := ω c
  have u (c) : MeasurePreserving (get c) (book b).μ (b c).μ :=
    measurePreserving_eval_infinitePi (fun i => (b i).μ) c
  refine ⟨book b,fun c ω => P c (get c ω),fun c i j => (m c i j).comp (u c).measurable,?_⟩
  intro s
  let c := code L J B r D s
  obtain ⟨d,e⟩ := sol c (mem_range_self _)
  refine ⟨fun ω => d (get c ω),fun i j z => ?_⟩
  exact ((u c).measureReal_preimage ((m c i j).not.setOf.nullMeasurableSet)).le.trans (e i j z)

end RandomFinitePartitions.Fixed
