import Mathlib.Order.SuccPred.Nat
import Paper7.OrderTour

/-!
# Paper 7, §9.2. Passing remainders in a finite past

We obtain the cells by a bottom-up stopping rule. Close a cell as soon as a
full descending segment of length 2k is available. A closed cell sends its
remainder at alternate depths exactly as in §9.2. The length invariant below
shows that this construction covers the forest without needing a separate
choice of maximal centers.

A vertex below a given top is recorded by its word of child labels, starting
at the top. The empty word is the top itself. At this stage vertex names and
all the finite choices live in a countable alphabet when I is countable.
-/

noncomputable section
open Classical
namespace Paper7.Ordering.Cells

variable {I : Type*}

abbrev Pool (I : Type*) := Finset (List I)

/-- One child step in the word tree. -/
def Child (u v : List I) : Prop := ∃ i, v = u ++ [i]

/-- Collect the top and the words sent up by its actual children. -/
def collect (C : Finset I) (A : I → Pool I) : Pool I :=
  insert [] (C.biUnion fun i => (A i).image (List.cons i))

variable {C : Finset I} {A : I → Pool I} {S : Pool I} {w v : List I} {k : ℕ}

@[simp] theorem root_collect : [] ∈ collect C A := by simp [collect]

@[simp] theorem cons_collect {i : I} :
    i :: w ∈ collect C A ↔ i ∈ C ∧ w ∈ A i := by simp [collect]

/-- No two consecutive prefixes of a surviving word are absent. -/
def Gaps (S : Pool I) : Prop :=
  ∀ w ∈ S, ∀ i < w.length, w.take i ∈ S ∨ w.take (i+1) ∈ S

/-- A solid child at a branching point forces all occupied branches there
to start with a solid child. This protects a branch next to a deletion. -/
def Solid (S : Pool I) : Prop :=
  ∀ w ∈ S, ∀ v ∈ S, ∀ i < w.length, i < v.length →
    w.take i = v.take i → v.take (i+1) ∈ S → w.take (i+1) ∈ S

/-- A word has an unbroken prefix of depth d. -/
def Stem (S : Pool I) (w : List I) (d : ℕ) : Prop :=
  d ≤ w.length ∧ ∀ i ≤ d, w.take i ∈ S

def Ready (k : ℕ) (S : Pool I) : Prop := ∃ w, Stem S w (2*k)

/-- Bounds and connectivity data for the pool arriving at the next vertex. -/
structure Good (k : ℕ) (S : Pool I) : Prop where
  root : ∀ w ∈ S, [] ∈ S
  gaps : Gaps S
  solid : Solid S
  size : ∀ w ∈ S, ∃ d < 2*k, Stem S w d ∧ w.length ≤ d + 2*k

theorem collect_gaps (ha : ∀ i ∈ C, Good k (A i)) : Gaps (collect C A) := by
  rintro (_|⟨i,w⟩) hw (_|j) hj
  · simp at hj
  · simp at hj
  · simp
  · obtain ⟨hi,hw⟩ := cons_collect.mp hw
    simp only [List.take_succ_cons, cons_collect, hi, true_and]
    exact (ha i hi).gaps w hw j (by simpa using hj)

theorem collect_solid (ha : ∀ i ∈ C, Good k (A i)) : Solid (collect C A) := by
  intro w hw v hv j hj hj' he h
  cases w with
  | nil => simp at hj
  | cons i w =>
    obtain ⟨hi,hw⟩ := cons_collect.mp hw
    cases j with
    | zero => exact cons_collect.mpr ⟨hi,(ha i hi).root w hw⟩
    | succ j =>
      cases v with
      | nil => simp at hj'
      | cons u v =>
        simp only [List.take_succ_cons,List.cons.injEq] at he
        obtain ⟨rfl,he⟩ := he
        obtain ⟨_,hv⟩ := cons_collect.mp hv
        exact cons_collect.mpr ⟨hi,(ha i hi).solid w hw v hv j (by simpa using hj)
          (by simpa using hj') he (cons_collect.mp h).2⟩

theorem open_good (hk : 2 ≤ k) (ha : ∀ i ∈ C, Good k (A i))
    (hn : ¬ Ready k (collect C A)) : Good k (collect C A) := by
  refine ⟨fun _ _ => root_collect, collect_gaps ha, collect_solid ha, ?_⟩
  rintro (_|⟨i,w⟩) hw
  · exact ⟨0, by omega, ⟨by simp, by simp⟩, by simp⟩
  obtain ⟨hi,hw⟩ := cons_collect.mp hw
  obtain ⟨d,hd,⟨hle,hstem⟩,hsize⟩ := (ha i hi).size w hw
  have hs : Stem (collect C A) (i :: w) (d+1) := by
    refine ⟨by simpa using hle, ?_⟩
    rintro (_|j) hj
    · simp
    · exact cons_collect.mpr ⟨hi,hstem _ (Nat.le_of_succ_le_succ hj)⟩
  have hne : d+1 ≠ 2*k := fun e => hn ⟨_,e ▸ hs⟩
  exact ⟨d+1,by omega,hs,by simp only [List.length_cons]; omega⟩

/-- At a closing vertex pass the alternate depths 0,2,...,2r−2. -/
def reserve (w : List I) (r : ℕ) : Pool I :=
  (Finset.range r).image (fun i => w.take (2*i))

theorem mem_reserve {r : ℕ} : v ∈ reserve w r ↔ ∃ i < r, w.take (2*i) = v := by
  simp [reserve]

theorem reserve_card {r : ℕ} (hr : 2*r ≤ w.length) : (reserve w r).card = r := by
  unfold reserve
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj he
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  have := congrArg List.length he
  simp only [List.length_take] at this
  omega

theorem reserve_even {r : ℕ} (hr : 2*r ≤ w.length) (hv : v ∈ reserve w r) :
    v.length % 2 = 0 ∧ v.length < 2*r := by
  obtain ⟨i,hi,rfl⟩ := mem_reserve.mp hv
  rw [List.length_take]
  omega

theorem reserve_prefix {r : ℕ} (hr : 2*r ≤ w.length) (hv : v ∈ reserve w r)
    {i : ℕ} (hi : i ≤ v.length) (he : i % 2 = 0) : v.take i ∈ reserve w r := by
  obtain ⟨j,hj,rfl⟩ := mem_reserve.mp hv
  rw [List.length_take] at hi
  rw [List.take_take, min_eq_left (by omega)]
  exact mem_reserve.mpr ⟨i/2,by omega,by rw [show 2*(i/2) = i by omega]⟩

theorem reserve_good {r : ℕ} (hr : r < k) (hw : 2*k ≤ w.length) :
    Good k (reserve w r) := by
  have hl : 2*r ≤ w.length := by omega
  have root : ∀ v ∈ reserve w r, [] ∈ reserve w r := by
    intro v hv
    simpa using reserve_prefix hl hv (Nat.zero_le _) rfl
  refine ⟨root, ?_, ?_, ?_⟩
  · intro v hv i hi
    by_cases he : i % 2 = 0
    · exact Or.inl (reserve_prefix hl hv hi.le he)
    exact Or.inr (reserve_prefix hl hv hi (by omega))
  · intro v hv u _ i hi h' _ hnext
    have := (reserve_even hl hnext).1
    rw [List.length_take, min_eq_left h'] at this
    exact reserve_prefix hl hv hi this
  · intro v hv
    have := (reserve_even hl hv).2
    exact ⟨0,by omega,⟨Nat.zero_le _,by simpa using root v hv⟩,by omega⟩

/-- Deleting the alternating reserve leaves no pair of consecutive holes.
At a fork we use solidity for the branch not chosen for the reserve. -/
theorem delete_gaps {r : ℕ} (hs : Stem S w (2*k)) (hr : r < k)
    (hg : Gaps S) (hb : Solid S) : Gaps (S \ reserve w r) := by
  have hl : 2*r ≤ w.length := by have := hs.1; omega
  intro v hv i hi
  have hv' := (Finset.mem_sdiff.mp hv).1
  simp only [Finset.mem_sdiff]
  by_cases h₁ : v.take i ∈ reserve w r
  · obtain ⟨he,hsz⟩ := reserve_even hl h₁
    rw [List.length_take, min_eq_left hi.le] at he hsz
    obtain ⟨j,hj,hj'⟩ := mem_reserve.mp h₁
    have len := congrArg List.length hj'
    simp only [List.length_take] at len
    have eq : 2*j = i := by omega
    rw [eq] at hj'
    have H : w.take (2*k) ∈ S := hs.2 _ le_rfl
    refine Or.inr ⟨hb v hv' _ H i hi ?_ ?_ ?_, ?_⟩
    · rw [List.length_take]
      omega
    · rw [List.take_take, min_eq_left (by omega), hj']
    · rw [List.take_take, min_eq_left (by omega)]
      exact hs.2 _ (by omega)
    · intro h₂
      have := (reserve_even hl h₂).1
      rw [List.length_take,min_eq_left hi] at this
      omega
  by_cases h₂ : v.take (i+1) ∈ reserve w r
  · obtain ⟨j,hj,hj'⟩ := mem_reserve.mp h₂
    have len := congrArg List.length hj'
    simp only [List.length_take] at len
    have he := congrArg (List.take i) hj'
    rw [List.take_take, List.take_take, min_eq_left (by omega), min_eq_left (by omega)] at he
    exact Or.inl ⟨he ▸ hs.2 i (by omega),h₁⟩
  exact (hg v hv' i hi).imp (fun h => ⟨h,h₁⟩) (fun h => ⟨h,h₂⟩)

/-- Words within two positions along a branch are adjacent in the square. -/
theorem prefix_edge {i : ℕ} (hi : i < w.length) :
    Steps Child 1 (w.take i) (w.take (i+1)) :=
  .edge ⟨_,List.take_succ_eq_append_getElem hi⟩

theorem short_edge (h : w.length ≤ 1) : Steps Child 1 [] w := by
  match w with
  | [] => exact (Steps.stay _).weaken (by omega)
  | [i] => exact .edge ⟨i,rfl⟩
  | i :: j :: a => simp at h

/-- Skip the holes on paths toward the root. If the root itself was removed,
all surviving depth-one words still meet through it in the square. -/
theorem Gaps.connected (h : Gaps S) : Connected Child S := by
  intro P hp
  have reduce (u) (hu : u ∈ S) :
      ∃ v ∈ S, v.length ≤ 1 ∧ (P u ↔ P v) := by
    induction u using WellFounded.induction (measure List.length).wf with
    | h u ih =>
      by_cases hs : u.length ≤ 1
      · exact ⟨u,hu,hs,Iff.rfl⟩
      have H := h u hu (u.length-2) (by omega)
      have he : u.length-2+1 = u.length-1 := by omega
      rw [he] at H
      have h₁ := prefix_edge (w := u) (i := u.length-1) (by omega)
      have h₂ := prefix_edge (w := u) (i := u.length-2) (by omega)
      rw [show u.length-1+1 = u.length by omega,List.take_length] at h₁
      rw [he] at h₂
      have go (a) (ha : a ∈ S) (hlt : a.length < u.length) (had : Steps Child 2 a u) :
          ∃ v ∈ S, v.length ≤ 1 ∧ (P u ↔ P v) := by
        obtain ⟨v,hv,hl,hp'⟩ := ih a hlt ha
        exact ⟨v,hv,hl,(Iff.intro (hp _ hu _ ha had.rev) (hp _ ha _ hu had)).trans hp'⟩
      rcases H with H | H
      · exact go _ H (by rw [List.length_take]; omega) (h₂.join h₁ le_rfl)
      · exact go _ H (by rw [List.length_take]; omega) (h₁.weaken (by omega))
  intro u hu v hv pu
  obtain ⟨a,ha,la,pa⟩ := reduce u hu
  obtain ⟨b,hb,lb,pb⟩ := reduce v hv
  exact pb.mpr (hp a ha b hb ((short_edge la).rev.join (short_edge lb) le_rfl) (pa.mp pu))

/-- The same deterministic choice of descending chain is used whenever
the finite record S is the same. -/
def give (k : ℕ) (S : Pool I) : Pool I :=
  if h : Ready k S then reserve h.choose (S.card % k) else S

def done (k : ℕ) (S : Pool I) : Pool I := S \ give k S

theorem give_subset (hk : 2 ≤ k) (S : Pool I) : give k S ⊆ S := by
  unfold give
  split
  · rename_i hs
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_reserve.mp hv
    have := Nat.mod_lt S.card (show 0 < k by omega)
    exact hs.choose_spec.2 _ (by omega)
  · exact Finset.Subset.refl _

theorem give_good (hk : 2 ≤ k) (ha : ∀ i ∈ C, Good k (A i)) :
    Good k (give k (collect C A)) := by
  unfold give
  split
  · rename_i hs
    exact reserve_good (Nat.mod_lt _ (by omega)) hs.choose_spec.1
  · exact open_good hk ha (by assumption)

theorem done_dvd (hk : 2 ≤ k) (S : Pool I) : k ∣ (done k S).card := by
  rw [done, Finset.card_sdiff_of_subset (give_subset hk S)]
  unfold give
  split
  · rename_i hs
    have := hs.choose_spec.1
    have := Nat.mod_lt S.card (show 0 < k by omega)
    rw [reserve_card (by omega)]
    exact Nat.dvd_sub_mod _
  · simp

theorem done_ordered (hk : 2 ≤ k) (ha : ∀ i ∈ C, Good k (A i)) :
    ∃ l, l.toFinset = done k (collect C A) ∧ Ordered Child l := by
  suffices h : Connected Child (done k (collect C A)) by
    obtain ⟨l,hl,ho⟩ := h.order
    refine ⟨l,?_,ho⟩
    rw [← hl]
    ext
    simp
  apply Gaps.connected
  unfold done give
  split
  · rename_i hs
    exact delete_gaps hs.choose_spec (Nat.mod_lt _ (by omega)) (collect_gaps ha) (collect_solid ha)
  · simp [Gaps]

theorem length_limit (h : Good k S) (hw : w ∈ S) : w.length < 4*k := by
  obtain ⟨d,hd,_,hle⟩ := h.size w hw
  omega

end Paper7.Ordering.Cells

