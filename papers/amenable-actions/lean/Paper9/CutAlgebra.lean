import Paper9.CutDefs
import Mathlib.Data.Set.Finite.Lattice

/-! §2.1. Boolean algebras of pieces, with no topology required on the
original space. A row of instructions is a finite-valued function. -/
open Set
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X D I J : Type} [Group G] [MulAction G X]
    {C : Set X → Prop} {A B : Set X}

structure Law (G : Type) [Group G] [MulAction G X] (C : Set X → Prop) : Prop where
  all : C univ
  compl : ∀ {s}, C s → C sᶜ
  inter : ∀ {s t}, C s → C t → C (s ∩ t)
  shift : ∀ g : G, ∀ {s}, C s → C ((g • ·) ⁻¹' s)

lemma Law.union (h : Law G C) (a : C A) (b : C B) : C (A ∪ B) := by
  simpa using h.compl (h.inter (h.compl a) (h.compl b))

lemma Law.someOf (h : Law G C) (s : Finset I) (u : I → Set X)
    (a : ∀ i, C (u i)) : C (⋃ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h.compl h.all
  | @insert i s _ ih => simpa using h.union (a i) ih

lemma Law.each (h : Law G C) (s : Finset I) (P : X → I → Prop)
    (a : ∀ i, C {x | P x i}) : C {x | ∀ i ∈ s, P x i} := by
  induction s using Finset.induction_on with
  | empty => simpa using h.all
  | @insert i s _ ih =>
    simpa [ofPred_and] using h.inter (a i) ih

def Read (C : Set X → Prop) (f : X → D) :=
  (range f).Finite ∧ ∀ v, C {x | f x = v}

lemma Law.flag (h : Law G C) (a : C A) : Read C (fun x => x ∈ A) := by
  refine ⟨toFinite _,fun v => ?_⟩
  by_cases hv : v
  · simpa [hv]
  simp [hv]; exact h.compl a

lemma Law.pair {E : Type} (h : Law G C) {d : X → D} {e : X → E}
    (a : Read C d) (b : Read C e) : Read C (fun x => (d x,e x)) := by
  refine ⟨(a.1.prod b.1).subset ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨mem_range_self _,mem_range_self _⟩
  rintro ⟨u,v⟩
  simpa [ofPred_and] using h.inter (a.2 u) (b.2 v)

lemma Law.rows [Finite I] (h : Law G C) {d : I → X → D}
    (a : ∀ i, Read C (d i)) : Read C (fun x i => d i x) := by
  let := Fintype.ofFinite I
  refine ⟨(Finite.pi' (t := fun i => range (d i)) fun i => (a i).1).subset ?_,fun v => ?_⟩
  · rintro _ ⟨x,rfl⟩ i
    exact mem_range_self _
  simpa [funext_iff] using h.each Finset.univ (fun x i => d i x = v i)
    (fun i => (a i).2 (v i))

structure Chart (G : Type) [Group G] [MulAction G X] (C : Set X → Prop)
    (A B : Set X) (I J : Type) where
  step : I → X → G × J
  read : ∀ i, Read C (step i)
  into : ∀ i x, x ∈ A → (step i x).1 • x ∈ B
  inj : ∀ i j x y, x ∈ A → y ∈ A → (step i x).2 = (step j y).2 →
    (step i x).1 • x = (step j y).1 • y → i = j ∧ x = y

def Packs (G : Type) [Group G] [MulAction G X] (C : Set X → Prop)
    (A B : Set X) (m n : ℕ) := Nonempty (Chart G C A B (Fin m) (Fin n))

theorem clopen_law [TopologicalSpace X] [ContinuousConstSMul G X] :
    Law G (IsClopen : Set X → Prop) :=
  ⟨isClopen_univ,fun a => a.compl,fun a b => a.inter b,
    fun g _ a => a.preimage (continuous_const_smul g)⟩

theorem clopen_packs [TopologicalSpace X] [CompactSpace X] {m n : ℕ} :
    Packs G IsClopen A B m n ↔ Fits G A B m n := by
  constructor
  · rintro ⟨p⟩
    refine ⟨⟨p.step,fun i => ?_,p.into,p.inj⟩⟩
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    exact ((p.read i).2 (p.step i x)).2.mem_nhds rfl
  rintro ⟨p⟩
  exact ⟨⟨p.step,fun i => ⟨(p.lc i).range_finite,(p.lc i).isClopen_fiber⟩,p.into,p.inj⟩⟩
end Paper9.Cut
