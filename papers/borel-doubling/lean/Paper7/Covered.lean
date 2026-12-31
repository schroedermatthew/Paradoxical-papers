import Paper7.CoveredRealization
import Paper7.ProfileHoles

/-!
# Paper 7, §12.3. A covered component of the nonpositive-height subgraph

Use signed height along the actual path, including every prefix.
Different vertices in the tree may project to a single rooted type.
Within this component equal rooted types have equal height, since the
reserved color detects level zero and every outgoing edge decreases
positive depth by exactly one.
-/

noncomputable section
open Paper7.Threshold Paper7.Growth Set Function Classical
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame.Covered

variable {n : ℕ} {A : Set (X n)} {x y : X n} {t : ℤ} {k j : ℕ}

/-- Paths in the subgraph of nonpositive height rooted at x. -/
inductive Path (x : X n) : ℤ → X n → Prop
  | root : Path x 0 x
  | step {t : ℤ} {y : X n} (h : Path x t y) (i : Palette n) (le : t + delta i y ≤ 0) :
      Path x (t + delta i y) (turn i y)

def component (x : X n) := {y | ∃ t, Path x t y}

/-- Prefix test in travel order, using the height convention of §3.2. -/
theorem Path.follow (p : Path x t y) (w : List (Palette n))
    (h : ∀ u, u <+: w → t + height u y ≤ 0) :
    Path x (t + height w y) (w.foldl (flip turn) y) := by
  induction w generalizing y t with
  | nil => simpa [height] using p
  | cons i w ih =>
    have le : t + delta i y ≤ 0 := by simpa [height] using h [i] ⟨w,rfl⟩
    rw [height,← add_assoc,List.foldl_cons]
    apply ih (p.step i le)
    rintro u ⟨v,rfl⟩
    have a := h (i::u) ⟨v,rfl⟩
    simpa [height,add_assoc] using a

private theorem height_snoc (w : List (Palette n)) (i : Palette n) (x : X n) :
    height (w ++ [i]) x = height w x + delta i (w.foldl (flip turn) x) := by
  induction w generalizing x with
  | nil => simp [height]
  | cons c w ih => simp [height,ih,add_assoc]; rfl

/-- The inductive component uses exactly the walks all of whose prefixes
have nonpositive height, including stationary and backtracking steps. -/
theorem path_iff_word : Path x t y ↔ ∃ w : List (Palette n),
    (∀ u, u <+: w → height u x ≤ 0) ∧ height w x = t ∧ w.foldl (flip turn) x = y := by
  constructor
  · intro p
    induction p with
    | root =>
      refine ⟨[],fun u hu => ?_,rfl,rfl⟩
      rw [hu.eq_of_length_le (Nat.zero_le _),height]
    | @step t y _ i le ih =>
      obtain ⟨w,hw,ht,hy⟩ := ih
      have he : height (w ++ [i]) x = t + delta i y := by rw [height_snoc,ht,hy]
      refine ⟨w ++ [i],?_,he,by rw [List.foldl_append,hy]; rfl⟩
      intro u hu
      by_cases h : u.length ≤ w.length
      · exact hw _ (List.prefix_of_prefix_length_le hu (List.prefix_append _ _) h)
      · rw [hu.eq_of_length_le (by simp;omega),he]
        exact le
  · rintro ⟨w,hw,rfl,rfl⟩
    simpa using (Path.root (x := x)).follow w (fun u hu => by simpa using hw u hu)

theorem Path.nonpos (p : Path x t y) : t ≤ 0 := by
  cases p with
  | root => exact le_rfl
  | step _ _ le => exact le

theorem Path.ball (p : Path x (-(k : ℤ)) y) :
    (↑(reach turn {y} k) : Set (X n)) ⊆ component x := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Paper7.Barrier.word_in_ball hz
  have h (u) (hu : u <+: w.reverse) : -(k : ℤ) + height u y ≤ 0 := by
    have a := (height_le u y).2
    have b := hu.length_le
    rw [List.length_reverse] at b
    omega
  have q := p.follow w.reverse h
  rw [List.foldl_reverse] at q
  exact ⟨_,q⟩

/-- A single infinite walk realizes all the balls simultaneously. -/
theorem ray (hn : 2 ≤ n) (x : X n) :
    ∃ z : ℕ → X n, z 0 = x ∧ (∀ k, ∃ i ∈ (star (z k)).inc, turn i (z k) = z (k+1)) ∧
      ∀ k : ℕ, Path x (-(k : ℤ)) (z k) := by
  have available (y : X n) : (star y).inc.Nonempty :=
    Finset.card_pos.mp (by rw [(star y).sizeIn]; omega)
  choose i hi using available
  let step := fun y => turn (i y) y
  let z := fun k : ℕ => step^[k] x
  have eq (k) : z (k+1) = turn (i (z k)) (z k) := iterate_succ_apply' step k x
  refine ⟨z,rfl,fun k => ⟨_,hi _,(eq k).symm⟩,fun k => ?_⟩
  induction k with
  | zero => simpa [z] using (Path.root (x := x))
  | succ k ih =>
    have h : delta (i (z k)) (z k) = -1 := by simp [delta,hi]
    rw [eq,show -((k.succ : ℕ) : ℤ) = -(k : ℤ) + delta (i (z k)) (z k) by omega]
    exact ih.step _ (by omega)

namespace Region
variable (R : Region A)

theorem depth_eq (h : x ∈ R.level k) (g : x ∈ R.level j) : k = j := by
  induction k generalizing j x with
  | zero => exact ((R.marker _ _ g).mp ((R.marker _ _ h).mpr rfl)).symm
  | succ k ih =>
    cases j with
    | zero => exact (R.marker _ _ h).mp ((R.marker _ _ g).mpr rfl)
    | succ j =>
      obtain ⟨i,hi⟩ := outgoing x
      exact congrArg Nat.succ (ih (R.up k x h i hi) (R.up j x g i hi))

theorem step (h : x ∈ R.level k) (i : Palette n) (hd : delta i x ≤ k) :
    ∃ j, turn i x ∈ R.level j ∧ (j : ℤ) = k - delta i x := by
  by_cases hi : i ∈ (star x).inc
  · exact ⟨_,R.down _ _ h i hi,by simp [delta,hi]⟩
  by_cases ho : i ∈ (star x).out
  · cases k with
    | zero => simp [delta,hi,ho] at hd
    | succ k => exact ⟨_,R.up _ _ h i ho,by simp [delta,hi,ho]⟩
  · rw [absent (fun a => a.elim hi ho)]
    exact ⟨_,h,by simp [delta,hi,ho]⟩

theorem depth (hx : x ∈ R.level 0) (p : Path x t y) :
    ∃ k, y ∈ R.level k ∧ t = -(k : ℤ) := by
  induction p with
  | root => exact ⟨_,hx,by simp⟩
  | @step t y h i le ih =>
    obtain ⟨k,hk,eq⟩ := ih
    obtain ⟨j,hj,ej⟩ := R.step hk i (by omega)
    exact ⟨_,hj,by omega⟩

theorem covered_component (hx : x ∈ R.level 0) : component x ⊆ A := by
  rintro y ⟨t,p⟩
  obtain ⟨k,hk,_⟩ := R.depth hx p
  exact R.covered k hk

/-- The boundary consists exactly of outgoing edges at height zero.
In particular every exit ends at signed height one. -/
theorem exit (hx : x ∈ R.level 0) (p : Path x t y) (i : Palette n) :
    turn i y ∉ component x ↔ t = 0 ∧ i ∈ (star y).out ∧ t + delta i y = 1 := by
  constructor
  · intro h
    have a : 0 < t + delta i y :=
      lt_of_not_ge fun le => h ⟨_,p.step i le⟩
    have b := p.nonpos
    by_cases hi : i ∈ (star y).inc
    · simp [delta,hi] at a
      omega
    by_cases ho : i ∈ (star y).out
    · simp only [delta,ite_eq_right hi,ite_eq_left ho] at a ⊢
      exact ⟨by omega,ho,by omega⟩
    · simp [delta,hi,ho] at a
      omega
  · rintro ⟨ht,hi,_⟩ ⟨u,q⟩
    obtain ⟨k,hk,ek⟩ := R.depth hx p
    obtain ⟨j,hj,_⟩ := R.depth hx q
    have h := R.down j _ hj i ((linked y i).mp hi)
    rw [invol i y] at h
    have := R.depth_eq h hk
    omega

/-- Equal projected rooted types have equal signed heights on this component. -/
theorem height_eq (hx : x ∈ R.level 0) {u : ℤ} (p : Path x t y) (q : Path x u y) : t = u := by
  obtain ⟨k,hk,ek⟩ := R.depth hx p
  obtain ⟨j,hj,ej⟩ := R.depth hx q
  rw [ek,ej,R.depth_eq hk hj]

end Region

/-- The last assertion of §12.3, simultaneously for all nonpositive
paths from the same root and all radii along a single injective ray. -/
theorem component_and_balls (hn : 2 ≤ n) (f : X n → X n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (move : ∀ x, ∃ g ∈ S, g • x = f x) :
    ∃ x : X n, component x ⊆ range f ∧ (component x).Infinite ∧
      (∀ y t u, Path x t y → Path x u y → t = u) ∧
      (∀ y t, Path x t y → ∀ i, turn i y ∉ component x ↔
        t = 0 ∧ i ∈ (star y).out ∧ t + delta i y = 1) ∧
      ∃ z : ℕ → X n, z 0 = x ∧ Injective z ∧
        (∀ k, ∃ i ∈ (star (z k)).inc, turn i (z k) = z (k+1)) ∧
        ∀ k : ℕ, Path x (-(k : ℤ)) (z k) ∧ (↑(reach turn {z k} k) : Set (X n)) ⊆ component x := by
  obtain ⟨R⟩ := regions hn f hf hi S move
  obtain ⟨x,hx⟩ := R.root
  obtain ⟨z,hz,step,depth⟩ := ray hn x
  have inj : Injective z := by
    intro k j h
    have a := depth k
    rw [h] at a
    have := R.height_eq hx a (depth j)
    omega
  have sub : range z ⊆ component x := by
    rintro _ ⟨k,rfl⟩
    exact ⟨_,depth k⟩
  exact ⟨x,R.covered_component hx,(Set.infinite_range_of_injective inj).mono sub,
    fun _ _ _ => R.height_eq hx,fun _ _ => R.exit hx,
    z,hz,inj,step,fun k => ⟨depth k,(depth k).ball⟩⟩

/-- A direct statement with words in travel order. It is essential to test
every prefix. A final height bound alone would allow a walk to leave first. -/
theorem covered_walks (hn : 2 ≤ n) (f : X n → X n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (move : ∀ x, ∃ g ∈ S, g • x = f x) :
    ∃ x : X n, ∀ w : List (Palette n), (∀ u, u <+: w → height u x ≤ 0) →
      w.foldl (flip turn) x ∈ range f := by
  obtain ⟨x,hx,_⟩ := component_and_balls hn f hf hi S move
  exact ⟨x,fun w h => hx ⟨_,Path.root.follow w fun u hu => by simpa using h u hu⟩⟩

end Paper7.TreeGame.Covered
