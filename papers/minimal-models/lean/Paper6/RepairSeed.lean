import Paper6.RepairData
import Paper6.InsertActualSingle

/-! # The Case I induction invariant (§§4.3, 9.3)

A row appears for the first time in the passage from k to k+1.
Earlier marks have no effect on it. Its old map is the scaled seed. -/

noncomputable section
namespace Paper6.Repair.Data
open Classical Finset Paper1 Paper5 TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes
open Flow Flow.Graph Board

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] (a : Data Γ B)

def size (J : ℕ → Shape Γ) (n : ℕ) :=
  max 1 ((range n).sup fun i => (J i).B.card)

abbrev copy (w : ℕ → a.rules.space) (k : ℕ) :=
  a.A.copyI a.one.symm a.H a.inc a.stay a.init.C w k

abbrev map (d : ℕ+) := C(a.test d,a.edge → ℤ)

def Equiv (d : ℕ+) (f : a.map d) : Prop :=
  ∀ (g : Γ) z e, f (g • z) (move g e) = f z e

def Sol (J : ℕ → Shape Γ) (w : ℕ → a.rules.space) (M : B → ℕ → Set Γ)
    (n k : ℕ) (d : ℕ+) (f : a.map d) : Prop :=
  ∀ z, (a.net z.1).Solution J (M z.1) n k (a.copy w k) (a.init.C k) ((k:ℤ)+1) (f z)

def Paths (J : ℕ → Shape Γ) (M : B → ℕ → Set Γ) (n k : ℕ) (d : ℕ+)
    (f : a.map d) (p : ℕ) : Prop :=
  ∀ z, (a.net z.1).short (a.init.C k) (protectedAt J (M z.1) k n) (f z) (size J n) p

def Ready (J : ℕ → Shape Γ) (w : ℕ → a.rules.space) (M : B → ℕ → Set Γ)
    (n k : ℕ) (d : ℕ+) : Prop :=
  ∃ (f : a.map d) (p : ℕ), a.Equiv d f ∧ a.Sol J w M n k d f ∧ a.Paths J M n k d f p

def start (k : ℕ) (d : ℕ+) : a.map d :=
  ⟨fun z => seed a.S (a.init.get d).map (k+1) z.2,seed_continuous _ _ _⟩

theorem start_eq (k : ℕ) (d : ℕ+) : a.Equiv d (a.start k d) := by
  intro g z e
  have eq : move g e = translate a.S g e := by cases e <;> rfl
  rw [eq]
  exact seed_equivariant a.S _ (a.init.get d).init _ g z.2 e

theorem start_loops (k : ℕ) (d : ℕ+) (z : a.test d) (e : a.edge)
    (loop : (a.net z.1).src e = (a.net z.1).dst e) : a.start k d z e = 0 := by
  rcases e with ⟨v,s⟩ | e
  · change v = v*s.val at loop
    exact (a.one.ne ((mul_left_cancel ((mul_one v).trans loop)).symm ▸ s.property)).elim
  rfl

theorem start_good (k : ℕ) (d : ℕ+) (hd : d.val ∣ k+1) (z : a.test d) (r : ℕ) :
    (a.net z.1).valid (a.init.C k) (a.start k d z) ∧
    (∀ v, (a.net z.1).divergence (a.start k d z) v = (k:ℤ)+1) ∧
    (a.net z.1).short (a.init.C k) ∅ (a.start k d z) r (r+1) := by
  obtain ⟨ok,_,div,sh⟩ := a.A.seed_properties a.S a.one.symm a.H a.inc a.stay _
    (a.init.get d).init (Finset.Subset.refl _) (Nat.succ_pos k) hd
    (Int.ofNat_le.mpr (a.init.cap k)) (a.init.slack k d hd) z.1 z.2 r
  exact ⟨ok,fun v => (div v).trans (by simp),sh⟩

theorem enter (J : ℕ → Shape Γ) (w : ℕ → a.rules.space) (M : B → ℕ → Set Γ)
    (k : ℕ) (d : ℕ+) (hd : d.val ∣ k+1) : a.Ready J w M k k d := by
  refine ⟨_,size J k + 1,a.start_eq k d,fun z => ?_,fun z => ?_⟩
  · obtain ⟨ok,div,_⟩ := a.start_good k d hd z 0
    exact ⟨ok,a.start_loops k d z,div,fun i h hi => ((not_lt_of_ge h) hi).elim⟩
  have empty : protectedAt J (M z.1) k k = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro v ⟨i,h,hi,_⟩
    omega
  rw [empty]
  exact (a.start_good k d hd z (size J k)).2.2

/-- Nonemptiness of Y₀ before there are witnesses. -/
theorem nonempty [Nonempty B] : Nonempty a.rules.space := by
  let z : a.test 1 := Classical.choice inferInstance
  have each (k) : ∃ f, a.rules.legal z.1 k f := by
    obtain ⟨ok,div,_⟩ := a.start_good k 1 (one_dvd _) z 0
    exact ⟨_,a.A.record_legal a.one.symm a.H a.inc a.stay ok (a.start_loops k 1 z) div⟩
  choose f hf using each
  exact ⟨⟨((z.1,fun _ _ => false),(fun _ _ _ => false),f),hf⟩⟩

end Paper6.Repair.Data
