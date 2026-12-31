import Paper7.OppositeFlow
import Paper7.ShortCountsWords
import Paper7.ShortCapacity

/-! # Paper 7, §15.5. Three rounds with all padding at the beginning

For the binary count the last round must contain the last step of
every nonempty word. In product order the first letter is that last
step. A word of length two starts moving in the middle round.
-/

noncomputable section
open Function Set Classical Paper7.Threshold
namespace Paper7.TreeGame.Fine.Choice

variable {f : X 2 → X 2} (s : Choice 2 3 f)

/-- Active traversals and the exchange inequality of §15.3. -/
def Normal : Prop :=
  (∀ z a i b, (s.w z).val = a ++ i :: b → turn i (run b z) ≠ run b z) ∧
  ∀ z y a b c d i, (s.w z).val = a ++ i :: b → (s.w y).val = c ++ i :: d →
    turn i (run b z) = run d y → 3 < max (b.length + c.length) (a.length + d.length)

/-- A crossing of color i departing at x with exactly k steps still
to follow. Lists retain the product order used by the choice. -/
def Traverses (k : ℕ) (i : Palette 2) (x : X 2) : Prop :=
  ∃ z a b, (s.w z).val = a ++ i :: b ∧ run b z = x ∧ a.length = k

open Short
open scoped Paper7.TreeGame.Fine

abbrev W := Word 2 3

def triple : List (Palette 2) → Triple 2
  | [] => (none,none,none)
  | [a] => (none,none,some a)
  | [a,b] => (none,some b,some a)
  | a :: b :: c :: _ => (some c,some b,some a)

def fst (t : W) := (triple t.val).1
def mid (t : W) := (triple t.val).2.1
def lst (t : W) := (triple t.val).2.2

def U := s.routes.src
def V := push fst s.U
def Wt := push mid s.V
def Z := push lst s.Wt

theorem nonneg_U (t x) : 0 ≤ s.U t x := (s.routes.bit t x).1
theorem nonneg_V (t x) : 0 ≤ s.V t x := s.nonneg_U t _
theorem nonneg_Wt (t x) : 0 ≤ s.Wt t x := s.nonneg_V t _

theorem mU : ∀ t, Measurable (s.U t) := s.routes.borel
theorem mV : ∀ t, Measurable (s.V t) := mpush fst s.mU
theorem mWt : ∀ t, Measurable (s.Wt t) := mpush mid s.mV

theorem end_mass (hi : Injective f) (x : X 2) :
    mass s.Z x = if x ∈ range f then 1 else 0 := by
  rw [← terminal s (by decide) hi x]
  apply Finset.sum_congr rfl
  rintro ⟨w,hw⟩ _
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,w⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  simp only [List.length_cons] at hw
  omega

def binaryData (hi : Injective f) : ShortData f False := by
  let a := fst
  let b := mid
  let c := lst
  let u := s.U
  let v := push a u
  let w := push b v
  let z := push c w
  have nu : ∀ t x, 0 ≤ u t x := fun t x => (s.routes.bit t x).1
  have nv : ∀ t x, 0 ≤ v t x := fun t _ => nu t _
  have nw : ∀ t x, 0 ≤ w t x := fun t _ => nv t _
  have mu : ∀ t, Measurable (u t) := s.routes.borel
  have mv : ∀ t, Measurable (v t) := mpush a mu
  have mw : ∀ t, Measurable (w t) := mpush b mv
  have start_mass (x) : mass u x = 1 := s.one_start x
  have end_mass (x) : mass z x = if x ∈ range f then 1 else 0 := s.end_mass hi x
  have end_le (x) : mass z x ≤ 1 := by rw [end_mass]; split <;> omega
  have ca (x) : sends (count a u) x + Short.wait a u x = mass u x ∧
      receives (count a u) x + Short.wait a u x = mass v x := conservation a u x
  have cb (x) : sends (count b v) x + Short.wait b v x = mass v x ∧
      receives (count b v) x + Short.wait b v x = mass w x := conservation b v x
  have cc (x) : sends (count c w) x + Short.wait c w x = mass w x ∧
      receives (count c w) x + Short.wait c w x = mass z x := conservation c w x
  refine ⟨count a u,count b v,count c w,
    measurable_count a u mu,measurable_count b v mv,measurable_count c w mw,
    fun i x => ⟨nonneg_count a u nu i x,nonneg_count b v nv i x,nonneg_count c w nw i x⟩,
    fun hs => hs.elim,?_,?_,?_,?_⟩
  · intro x
    change sends (count a u) x ≤ 1
    have := nonneg_wait a u nu x
    have := (ca x).1
    have := start_mass x
    omega
  · intro x
    change receives (count c w) x ≤ 1
    have := nonneg_wait c w nw x
    have := (cc x).2
    have := end_le x
    omega
  · intro x
    change receives (count b v) x ≤ sends (count c w) x + (1 - receives (count c w) x)
    have := nonneg_wait b v nv x
    have := (cb x).2
    have := cc x
    have := end_le x
    omega
  · intro x
    rw [div_eq]
    have := start_mass x
    have := end_mass x
    have := ca x
    have := cb x
    have := cc x
    split <;> split_ifs at * <;> omega

end Paper7.TreeGame.Fine.Choice
