import Paper7.TreeRoutes

/-! # Paper 7, §3.2. Turning a finite packing into the routes of a game

One index consists of a source tag and a label in the finite range of the
code. Reversing its word at the proposed endpoint determines the only
possible start, even when the underlying rooted types repeat. -/

noncomputable section
open Classical Function Set
open Paper7.Arrays.Example (Γ)
open Paper2.Marks (walk)
namespace Paper7.TreeGame
variable {n m k : ℕ}

theorem ends_at (w : List (Threshold.Palette n)) (f : X n → ℤ) (x : X n) :
    ends w f x = f (walk turn w x) := by
  induction w generalizing f with
  | nil => rfl
  | cons c w ih => exact ih _

def path (g : Γ n) := (as_word g⁻¹).choose

theorem path_end (g : Γ n) (x : X n) : walk turn (path g) x = g⁻¹ • x := by
  rw [← smul_word, path, (as_word g⁻¹).choose_spec]

namespace Label
variable (l : Code (Γ n) (X n) m k)
abbrev Index := Fin m × range l

def enabled (a : Index l) (x : X n) : Prop := l (x,a.1) = a.2.val

def routes (hm : ∀ t, MeasurableSet {p | l p = t}) : Routes n (Index l) where
  word a := path a.2.val.1
  src a x := if enabled l a x then 1 else 0
  bit _ _ := by split <;> omega
  borel a := measurable_const.ite
    ((hm a.2.val).preimage (measurable_id.prodMk (measurable_const (a := a.1)))) measurable_const

variable [Fintype (range l)] (hm : ∀ t, MeasurableSet {p | l p = t})

theorem departures (x : X n) : (routes l hm).departures x = m := by
  unfold Routes.departures
  rw [Fintype.sum_prod_type]
  have each (i : Fin m) : (∑ t : range l, (routes l hm).src (i,t) x) = 1 := by
    let b : range l := ⟨l (x,i),mem_range_self _⟩
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) ?_]
    · exact ite_eq_left (show enabled l (i,b) x from rfl)
    · intro a _ ha
      exact ite_eq_right (show ¬ enabled l (i,a) x from fun h => ha (Subtype.ext (Eq.symm h)))
  simp [each]

def reaches (x : X n) (a : Index l) : Prop := enabled l a (a.2.val.1⁻¹ • x)

def incoming (x : X n) := Finset.univ.filter (reaches l x)

theorem arrival_count (x : X n) :
    (routes l hm).arrivals x = ((incoming l x).card : ℤ) := by
  unfold Routes.arrivals
  simp only [routes, ends_at, path_end, incoming, reaches, Finset.sum_boole]
  rfl

theorem arrival_unique (hi : Injective (dispatch l)) (x : X n) :
    Set.InjOn (fun a : Index l => a.2.val.2) (incoming l x) := by
  intro a ha b hb he
  have ea : l (a.2.val.1⁻¹ • x,a.1) = a.2.val := (Finset.mem_filter.mp ha).2
  have eb : l (b.2.val.1⁻¹ • x,b.1) = b.2.val := (Finset.mem_filter.mp hb).2
  have hw : (a.2.val.1⁻¹ • x,a.1) = (b.2.val.1⁻¹ • x,b.1) := by
    apply hi
    simp only [dispatch,ea,eb,smul_inv_smul]
    exact Prod.ext rfl he
  exact Prod.ext (congrArg (Prod.snd (α := X n)) hw)
    (Subtype.ext (ea.symm.trans ((congrArg l hw).trans eb)))

theorem arrivals (hi : Injective (dispatch l)) (x : X n) :
    (routes l hm).arrivals x ≤ k := by
  rw [arrival_count]
  have h := Finset.card_le_univ ((incoming l x).image (fun a => a.2.val.2))
  rw [Finset.card_image_of_injOn (arrival_unique l hi x),Fintype.card_fin] at h
  exact_mod_cast h

end Label

/-- §§3.2–3.5. The obstruction now starts with the Borel packing itself. -/
theorem no_packing [NeZero n] (hk : k < n) : ¬ Packs (Γ n) (X n) (k+1) k := by
  rintro ⟨l,hf,hm,hi⟩
  let := hf.fintype
  apply hk.not_ge
  apply (Label.routes l hm).obstruction k (Label.arrivals l hm hi)
  intro x
  rw [Label.departures]
  simp

end Paper7.TreeGame
