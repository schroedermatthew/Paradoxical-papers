import Paper2.Graph

/-! The load form of §2.1. At slot level the Cantor–Bernstein construction
keeps an increasing initial segment on the left. We keep its length and count
the copies contributed by each color. -/

noncomputable section
open Classical Filter Topology
namespace Paper2

variable {I : Type*} [Fintype I]

/-- Take the first n slots in a fixed enumeration of the row w. -/
def takeSlots (w : I → ℕ) : ℕ → I → ℕ
  | 0 => 0
  | n+1 =>
    let f := takeSlots w n
    if h : ∃ i, f i < w i then fun i => f i + if i = h.choose then 1 else 0 else f

theorem takeSlots_mono (w : I → ℕ) : Monotone (takeSlots w) := by
  apply monotone_nat_of_le_succ
  intro n i
  rw [takeSlots]
  dsimp only
  split
  · exact Nat.le_add_right ..
  · exact le_rfl

theorem takeSlots_le (w : I → ℕ) (n : ℕ) : takeSlots w n ≤ w := by
  induction n with
  | zero => exact fun _ => Nat.zero_le _
  | succ n ih =>
    intro i
    rw [takeSlots]
    dsimp only
    split
    next h =>
      by_cases he : i = h.choose
      · subst i
        simpa using Nat.succ_le_of_lt h.choose_spec
      · simpa [he] using ih i
    · exact ih i

theorem takeSlots_total (w : I → ℕ) {n : ℕ} (h : n ≤ ∑ i, w i) :
    ∑ i, takeSlots w n i = n := by
  induction n with
  | zero => simp [takeSlots]
  | succ n ih =>
    specialize ih (by omega)
    have hex : ∃ i, takeSlots w n i < w i := by
      by_contra! h'
      have hlo := Finset.sum_le_sum (s := Finset.univ) fun i _ => h' i
      omega
    rw [takeSlots]
    dsimp only
    rw [dite_eq_left hex]
    simp [Finset.sum_add_distrib, ih]

theorem stabilizes {s : ℕ → ℕ} {k : ℕ} (hm : Monotone s) (hb : ∀ n, s n ≤ k) :
    ∃ l, ∀ᶠ n in atTop, s n = l := by
  have hf : (Set.range s).Finite :=
    (Set.finite_Iic k).subset (by rintro _ ⟨n,rfl⟩; exact hb n)
  obtain ⟨l,hl,h⟩ := hf.toFinset.exists_max_image id ⟨s 0, hf.mem_toFinset.mpr (Set.mem_range_self 0)⟩
  obtain ⟨m,rfl⟩ := hf.mem_toFinset.mp hl
  refine ⟨s m, eventually_atTop.2 ⟨m, fun n hn => le_antisymm ?_ (hm hn)⟩⟩
  exact h _ (hf.mem_toFinset.mpr (Set.mem_range_self n))

namespace Graph
variable {V : Type*} [TopologicalSpace V] (G : Graph V I)

structure Offers (A : Set V) (w : V → I → ℕ) (k : ℕ) : Prop extends G.Valid w where
  lc : IsLocallyConstant w
  source : ∀ x ∈ A, k ≤ ∑ i, w x i
  target : ∀ x ∉ A, ∑ i, w x i ≤ k

def incoming (w : V → I → ℕ) (s : V → ℕ) (x : V) (i : I) :=
  takeSlots (w (G.turn i x)) (s (G.turn i x)) i

variable {G} {A : Set V} {a b : V → I → ℕ} {k : ℕ}

omit [Fintype I] in
theorem Valid.turn_eq {α : Type*} [Zero α] {f : V → I → α} (h : G.Valid f) (x : V) (i : I) :
    f (G.turn i x) i = f x i := by
  by_cases hx : x ∈ G.active i
  · exact h.symm _ _ hx
  rw [h.off _ _ hx,h.off _ _ (by
    intro ht
    exact hx (G.invol i x ▸ G.stays i _ ht))]

theorem incoming_le (h : G.Valid a) (s : V → ℕ) (x : V) : ∑ i, G.incoming a s x i ≤ ∑ i, a x i := by
  apply Finset.sum_le_sum
  intro i _
  exact (takeSlots_le _ _ i).trans_eq (h.turn_eq x i)

theorem incoming_mono (G : Graph V I) (a : V → I → ℕ) {s t : V → ℕ} (h : s ≤ t)
    (x : V) : ∑ i, G.incoming a s x i ≤ ∑ i, G.incoming a t x i :=
  Finset.sum_le_sum fun i _ => takeSlots_mono _ (h (G.turn i x)) i

theorem incoming_lc (G : Graph V I) {s : V → ℕ} (ha : IsLocallyConstant a)
    (hs : IsLocallyConstant s) : IsLocallyConstant (G.incoming a s) :=
  locallyConstant_pi fun i => ((ha.comp₂ hs fun w n => takeSlots w n i).comp_continuous
    (G.turn i).continuous)

def step (G : Graph V I) (a b : V → I → ℕ) (k : ℕ) (s : V → ℕ) (x : V) :=
  if x ∈ G.left then k - ∑ i, G.incoming b (fun y => k - s y) x i
  else ∑ i, G.incoming a s x i

theorem step_mono (G : Graph V I) (a b : V → I → ℕ) (k : ℕ) :
    Monotone (G.step a b k) := by
  intro s t h x
  unfold step
  split
  · exact Nat.sub_le_sub_left (G.incoming_mono b (fun y => Nat.sub_le_sub_left (h y) k) x) _
  · exact G.incoming_mono a h x

theorem step_lc (G : Graph V I) (ha : IsLocallyConstant a) (hb : IsLocallyConstant b)
    (k : ℕ) {s : V → ℕ} (hs : IsLocallyConstant s) :
    IsLocallyConstant (G.step a b k s) :=
  lc_if G.left_clopen
    ((G.incoming_lc hb (hs.comp (fun n => k-n))).comp fun w => k - ∑ i, w i)
    ((G.incoming_lc ha hs).comp fun w => ∑ i, w i)
end Graph
end Paper2
