import FiniteSeries.Palette

/-! # §2.2. Binary position records and descent of invariance -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Paint

/-- Optional regularity preserved by local rules on a finite window. -/
def Preserved (G : Type) [Group G] [MulAction G X] (Ω : (X → ℕ) → Prop) :=
  ∀ (c z : X → ℕ) (W : Finset G), Ω c →
    (∀ x y, c x = c y → (∀ t ∈ W, c (t • x) = c (t • y)) → z x = z y) → Ω z

def Detect (Ω : (X → ℕ) → Prop) (K H : Subgroup G) (T : Finset G) (c : X → ℕ) :=
  Measurable c ∧ (∀ a ∈ K, ∀ x, c (a • x) = c x) ∧
    (∀ t ∈ T, ∀ x, c (t • x) = c x → ∃ a ∈ H, a • x = t • x) ∧ Ω c

def Descent (D J : Subgroup G) (W : Finset G) :=
  ∀ t ∈ W, ∀ a ∈ D, ∃ u ∈ W, ∃ b ∈ J, t*a = b*u

variable {Ω : (X → ℕ) → Prop} {J D H : Subgroup G} {W T : Finset G} {c : X → ℕ}

theorem bits (v : ℕ) : ∃ b : ℕ → Fin v → Bool,
    ∀ i j, i < 2^v → j < 2^v → b i = b j → i = j := by
  let e := (Fintype.equivFin (Fin v → Bool)).symm
  have s : Fintype.card (Fin v → Bool) = 2^v := by simp
  refine ⟨fun i => if h : i < 2^v then e ⟨i,s ▸ h⟩ else fun _ => false,?_⟩
  intro i j hi hj eq
  simp only [dite_eq_left hi,dite_eq_left hj] at eq
  exact congrArg Fin.val (e.injective eq)

/-- Use a least distinguishing record. Padding duplicates a valid
position, so the alphabet can omit the blank symbol. -/
theorem reduce [MeasurableConstSMul G X] (reg : Preserved G Ω) (old : Detect Ω J H T c)
    (sub : D ≤ J) (d : Descent D J W) (inc : T ⊆ W)
    {v : ℕ} (pos : 0 < v) (bound : ∀ x, c x < 2^v) :
    ∃ z : X → ℕ, Detect Ω D H T z ∧ ∀ x, z x < (2*v)^W.card := by
  obtain ⟨b,hb⟩ := bits v
  let Z := ↥W → Fin v × Bool
  let e := (Fintype.equivFin Z).symm
  have size : Fintype.card Z = (2*v)^W.card := by
    simp [Z,mul_comm]
  let fits (p : Z) (x : X) := ∀ i, b (c x) (p i).1 = (p i).2
  let ok (p : Z) (x : X) := fits p x ∧
    ∀ t : ↥W, fits p (t.val • x) → c (t.val • x) = c x
  have m (p : Z) : Measurable (fits p) := Measurable.forall fun i : ↥W =>
    ((measurable_of_countable (fun a => b a (p i).1)).comp old.1).eq measurable_const
  have test (p) : Measurable (ok p) := (m p).and (Measurable.forall fun t : ↥W =>
    ((m p).comp (measurable_const_smul _)).imp
      ((old.1.comp (measurable_const_smul _)).eq old.1))
  have ex (x) : ∃ i, ok (e i) x := by
    have hit (t : ↥W) : ∃ i, b (c (t.val • x)) i = b (c x) i → c (t.val • x) = c x := by
      by_contra! no
      exact (no ⟨0,pos⟩).2 (hb _ _ (bound _) (bound _) (funext fun i => (no i).1))
    choose k hk using hit
    obtain ⟨i,h⟩ := e.surjective (fun t => (k t,b (c x) (k t)))
    exact ⟨i, by rw [h];exact ⟨fun _ => rfl,fun t ht => hk t (ht t)⟩⟩
  obtain ⟨a,ma,ha,mn⟩ := first_piece (fun i => ok (e i)) (fun i => test _) ex
  have inv (g) (hg : g ∈ D) (x) : a (g • x) ≤ a x := by
    apply mn
    refine ⟨by unfold fits;rw [old.2.1 _ (sub hg)];exact (ha _).1,?_⟩
    intro t mt
    obtain ⟨u,hu,y,hy,eq⟩ := d _ t.property _ hg
    have q : c (t.val • g • x) = c (u • x) := by
      rw [← mul_smul,eq,mul_smul,old.2.1 _ hy]
    rw [q,old.2.1 _ (sub hg)]
    exact (ha x).2 ⟨u,hu⟩ (by unfold fits at mt;rw [q] at mt;exact mt)
  have b' : Measurable a := measurable_to_countable' fun i => (ma i).setOf
  refine ⟨fun x => (a x).val,⟨(measurable_of_countable Fin.val).comp b',?_,?_,?_⟩,
    fun x => size ▸ (a x).isLt⟩
  · intro g hg x
    exact congrArg Fin.val (le_antisymm (inv g hg x)
      (by simpa using inv _ (D.inv_mem hg) (g • x)))
  · intro t ht x eq
    have v' := (ha (t • x)).1
    rw [show a (t • x) = a x from Fin.ext eq] at v'
    exact old.2.2.1 t ht x ((ha x).2 ⟨t,inc ht⟩ v')
  apply reg c _ W old.2.2.2
  intro x y h k
  have same (p) : ok p x ↔ ok p y := by
    unfold ok fits
    simp_rw [h,show ∀ t : ↥W, c (t.val • x) = c (t.val • y) from fun t => k _ t.property]
  exact congrArg Fin.val (le_antisymm (mn _ _ ((same _).mpr (ha _)))
    (mn _ _ ((same _).mp (ha _))))

end Paint
end FiniteSeries
