import Paper5.BoundarySubgroup
import Paper5.Comparison

/-!
# Paper 5, §9.3. Two pieces per target

The first row of Paper 4's ladder still uses two clopens. On the other
rows we only need openness or closedness, since a level is a translate
of the corresponding piece of the second row.
-/

noncomputable section

namespace Paper5.Scale

open Paper4 Boundary
open scoped Pointwise

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]

/-- The level construction of Paper 4, Corollary 23, with the regularity
of the second row tracked separately. -/
theorem open_ladder {a b : Γ} {Q : Bool × Bool → Set X}
    (hQ : IsSolution Set.univ Prod.fst (pairMove fun t => cond t a b) Q) (ha' : IsClopen (Q (true,false)))
    (hb' : ∀ s, IsOpen (Q (false,s)) ∨ IsClosed (Q (false,s))) (n : ℕ) :
    ∃ R : Fin (n + 1) × Bool → Set X,
      IsSolution Set.univ Prod.fst (fun i : Fin (n + 1) × Bool => cond i.2 1 (ladder a b n i.1)) R ∧
        ∀ i, IsOpen (R i) ∨ IsClosed (R i) := by
  have h5 := hQ.toIsPacking.pair_iff (g := fun t => cond t a b)
  have ha : ∀ y, y ∈ Q (true, true) ↔ a⁻¹ • y ∉ Q (true, false) := h5 true
  have hb : ∀ y, y ∈ Q (false, true) ↔ b⁻¹ • y ∉ Q (false, false) := h5 false
  set U := Q (true, false)
  have hneq : ∀ x i i', x ∈ Q i → i ≠ i' → x ∉ Q i' := fun x i i' h1 h2 h3 => h2 (hQ.disjoint x _ _ h1 h3)
  have haU : ∀ y, y ∈ a • U ↔ y ∉ Q (true, true) := fun y => by
    rw [Set.mem_smul_set_iff_inv_smul_mem, ha, not_not]
  have hUa : U ⊆ a • U := fun y hy => (haU y).2 fun h => hneq y _ _ hy (by simp) h
  -- the gap is `B = Q b ⊔ Q b⁻¹`
  have hB : ∀ y, y ∈ a • U \ U ↔ y ∈ Q (false, true) ∨ y ∈ Q (false, false) := by
    intro y
    rw [Set.mem_sdiff, haU]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨_ | _, _ | _⟩, hi⟩ := hQ.cover y (Set.mem_univ _)
      · exact Or.inr hi
      · exact Or.inl hi
      · exact absurd hi h2
      · exact absurd hi h1
    · rintro (h1 | h1) <;> exact ⟨hneq y _ _ h1 (by simp), hneq y _ _ h1 (by simp)⟩
  let R : Fin (n + 1) × Bool → Set X := fun i =>
    Fin.cases (motive := fun _ => Set X) (cond i.2 (a ^ n • U)ᶜ U) (fun k => a ^ (k : ℕ) • Q (false, i.2)) i.1
  have hR0 : R (0, true) = (a ^ n • U)ᶜ := rfl
  have hR1 : R (0, false) = U := rfl
  have hRs : ∀ (k : Fin n) b, R (k.succ, b) = a ^ (k : ℕ) • Q (false, b) := fun _ _ => rfl
  have hlevel : ∀ (k : Fin n) b x, x ∈ R (k.succ, b) → x ∈ a ^ (k : ℕ) • (a • U \ U) := by
    intro k b x hx
    rw [hRs] at hx
    refine Set.smul_set_mono (fun y hy => (hB y).2 ?_) hx
    cases b
    · exact Or.inr hy
    · exact Or.inl hy
  have h0 : ∀ k, U ⊆ a ^ k • U := fun k => by
    have h1 := pow_smul_mono hUa (Nat.zero_le k)
    rwa [pow_zero, one_smul] at h1
  have hin : ∀ (k : Fin n) b x, x ∈ R (k.succ, b) → x ∈ a ^ n • U ∧ x ∉ U := by
    intro k b x hx
    have h1 := mem_level.1 (hlevel k b x hx)
    exact ⟨pow_smul_mono hUa k.2 h1.1, fun h2 => h1.2 (h0 _ h2)⟩
  refine ⟨R, ⟨isPacking_of_pairs ?_ ?_, ?_⟩, ?_⟩
  · -- the pieces are disjoint
    rintro x ⟨j, c⟩ ⟨j', c'⟩ h1 h2
    induction j using Fin.cases with
    | zero =>
      induction j' using Fin.cases with
      | zero =>
        cases c <;> cases c'
        · rfl
        · exact absurd (h0 n h1) h2
        · exact absurd (h0 n h2) h1
        · rfl
      | succ k' =>
        have h3 := hin k' c' x h2
        cases c
        · exact absurd h1 h3.2
        · exact absurd h3.1 h1
    | succ k =>
      have h3 := hin k c x h1
      induction j' using Fin.cases with
      | zero =>
        cases c'
        · exact absurd h2 h3.2
        · exact absurd h3.1 h2
      | succ k' =>
        have h4 : k = k' := Fin.ext (level_unique hUa (hlevel k c x h1) (hlevel k' c' x h2))
        subst h4
        rw [hRs, Set.mem_smul_set_iff_inv_smul_mem] at h1 h2
        have h5 := congrArg Prod.snd (hQ.disjoint _ _ _ h1 h2)
        change c = c' at h5
        rw [h5]
  · -- the two pieces of each copy
    intro j y
    induction j using Fin.cases with
    | zero =>
      change y ∉ a ^ n • U ↔ (a ^ n)⁻¹ • y ∉ U
      rw [Set.mem_smul_set_iff_inv_smul_mem]
    | succ k =>
      change y ∈ a ^ (k : ℕ) • Q (false, true) ↔
        (a ^ (k : ℕ) * b * (a ^ (k : ℕ))⁻¹)⁻¹ • y ∉ a ^ (k : ℕ) • Q (false, false)
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem, hb, smul_smul, smul_smul]
      have h6 : (a ^ (k : ℕ))⁻¹ * (a ^ (k : ℕ) * b * (a ^ (k : ℕ))⁻¹)⁻¹ = b⁻¹ * (a ^ (k : ℕ))⁻¹ := by group
      rw [h6]
  · -- the pieces cover
    intro x _
    by_cases h1 : x ∈ a ^ n • U
    · by_cases h2 : x ∈ U
      · exact ⟨(0, false), h2⟩
      · obtain ⟨k, hk, h3⟩ := exists_level h1 h2
        rw [Set.mem_smul_set_iff_inv_smul_mem, hB] at h3
        rcases h3 with h3 | h3
        · exact ⟨(Fin.succ ⟨k, hk⟩, true), Set.mem_smul_set_iff_inv_smul_mem.2 h3⟩
        · exact ⟨(Fin.succ ⟨k, hk⟩, false), Set.mem_smul_set_iff_inv_smul_mem.2 h3⟩
    · exact ⟨(0, true), h1⟩
  · rintro ⟨j, c⟩
    induction j using Fin.cases with
    | zero =>
      cases c
      · exact Or.inl ha'.2
      · exact Or.inl (isClopen_smul ha' _).compl.2
    | succ k =>
      rw [hRs, show ∀ (d : Γ) (S : Set X), d • S = (fun x => d⁻¹ • x) ⁻¹' S from
        fun d S => Set.ext fun _ => Set.mem_smul_set_iff_inv_smul_mem]
      exact (hb' c).imp (fun h => h.preimage (continuous_const_smul _))
        (fun h => h.preimage (continuous_const_smul _))

/-- The negative `b` ray together with its finite prefixes and the empty word. -/
def line : Set (Word Bool) := {w | ∀ n, w n = none ∨ w n = some (false,false)}

theorem closed_line : IsClosed line := by
  unfold line
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n => (Word.isClopen_letter n none).1.union
    (Word.isClopen_letter n (some (false,false))).1

theorem line_of_stop {w : Word Bool} (h : w 0 = none) : w ∈ line := by
  intro n
  left
  induction n with
  | zero => exact h
  | succ n ih => exact w.ended ih

def row : Bool × Bool → Set (Word Bool)
  | (true,s) => {w | w 0 = some (true,s)}
  | (false,true) => {w | w 0 = some (false,true)} ∪ line
  | (false,false) => {w | w 0 = some (false,false)} \ line

theorem line_pull {w : Word Bool} (h : w 0 ≠ some (false,true)) :
    b⁻¹ • w ∈ line ↔ w ∈ line := by
  change FreeGroup.mk [(false,false)] • w ∈ line ↔ _
  rw [Word.smul_letter, Word.push_of_ne (show w 0 ≠ some (bar (false,false)) from h)]
  constructor
  · exact fun hw n => hw (n+1)
  · rintro hw (_ | n)
    · exact Or.inr rfl
    · exact hw n

theorem seed : IsSolution Set.univ Prod.fst (pairMove fun t => cond t a b) row := by
  refine ⟨isPacking_of_pairs (g := fun t => cond t a b) ?_ ?_, ?_⟩
  · intro w
    have hl : w ∈ line → w 0 = none ∨ w 0 = some (false,false) := fun h => h 0
    rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩
    all_goals simp [row]
    all_goals grind
  · rintro (_ | _) y
    · change y 0 = some (false,true) ∨ y ∈ line ↔
        ¬ ((b⁻¹ • y : Word Bool) 0 = some (false,false) ∧ b⁻¹ • y ∉ line)
      have he : (b⁻¹ • y : Word Bool) 0 = some (false,false) ↔ y 0 ≠ some (false,true) := by
        change (FreeGroup.mk [(false,false)] • y) 0 = _ ↔ _
        rw [Word.smul_letter]
        exact first_push _ _
      by_cases hy : y 0 = some (false,true)
      · simp [he, hy]
      · simp [he, line_pull hy, hy]
    · change y 0 = some (true,true) ↔ (FreeGroup.mk [(true,false)] • y) 0 ≠ some (true,false)
      rw [Word.smul_letter, Ne, first_push, not_not]
      rfl
  · intro x _
    rcases h : x 0 with _ | ⟨_ | _, _ | _⟩
    · exact ⟨(false,true), Or.inr (line_of_stop h)⟩
    · by_cases hl : x ∈ line
      · exact ⟨(false,true), Or.inr hl⟩
      · exact ⟨(false,false), h, hl⟩
    · exact ⟨(false,true), Or.inl h⟩
    · exact ⟨(true,false), h⟩
    · exact ⟨(true,true), h⟩

omit [ContinuousConstSMul Γ X] in
/-- **Theorem C(b)** from the common factor. All pieces are nonempty
even when the given map is not onto. -/
theorem two_per_copy [Nonempty X] (ρ : Base →* Γ) (p : C(X, Word Bool))
    (he : ∀ g x, p (ρ g • x) = g • p x) {m : ℕ} (hm : 2 ≤ m) :
    ∃ (s : Fin m × Bool → Γ) (P : Fin m × Bool → Set X),
      IsSolution Set.univ Prod.fst s P ∧ ∀ t, (P t).Nonempty ∧ (IsOpen (P t) ∨ IsClosed (P t)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m-1, by omega⟩
  have hu : IsClopen (row (true,false)) := Word.isClopen_letter 0 (some (true,false))
  have hb : ∀ s, IsOpen (row (false,s)) ∨ IsClosed (row (false,s)) := by
    rintro (_ | _)
    · exact Or.inl ((Word.isOpen_letter 0 (some (false,false))).sdiff closed_line)
    · exact Or.inr ((Word.isClopen_letter 0 (some (false,true))).1.union closed_line)
  obtain ⟨R, hR, hc⟩ := open_ladder seed hu hb n
  let s := fun t : Fin (n+1) × Bool => cond t.2 1 (ρ (ladder a b n t.1))
  let P := fun t => p ⁻¹' R t
  have hs : IsSolution Set.univ Prod.fst s P := by
    refine ⟨isPacking_of_pairs (g := fun j => ρ (ladder a b n j)) ?_ ?_, ?_⟩
    · exact fun x i j hi hj => hR.disjoint (p x) _ _ hi hj
    · intro i y
      change p y ∈ R (i,true) ↔ p ((ρ _)⁻¹ • y) ∉ R (i,false)
      rw [← map_inv, he]
      exact hR.toIsPacking.pair_iff (g := ladder a b n) i (p y)
    · exact fun x _ => hR.cover (p x) (Set.mem_univ _)
  exact ⟨s, P, hs, fun t => ⟨nonempty_of_pairs hm hs t, (hc t).imp
    (fun h => h.preimage p.continuous) (fun h => h.preimage p.continuous)⟩⟩

/-- The two unmodified clopen pairs leave only the empty word unused. -/
theorem fits_of_map (ρ : Base →* Γ) (p : C(X, Word Bool))
    (he : ∀ g x, p (ρ g • x) = g • p x) : Fits Γ X 2 1 := by
  classical
  let A := fun t : Bool × Bool => {x : X | p x 0 = some t}
  let U := {x : X | p x 0 = none}
  let g := fun t : Bool × Bool => cond t.2 1 (ρ (FreeGroup.of t.1))
  have hc (t) : IsClopen (A t) := (Word.isClopen_letter 0 (some t)).preimage p.continuous
  have hu : IsClopen U := (Word.isClopen_letter 0 none).preimage p.continuous
  refine ⟨stack U 1, stack_lc hu 1, Moves.symm ?_⟩
  let R : Option (Bool × Bool) → Set X := fun t => {x | p x 0 = t}
  refine ⟨Option (Bool × Bool), inferInstance, R, fun t => t.elim 1 g, ?_, ?_, ?_⟩
  · rintro (_ | t)
    · exact hu
    · exact hc t
  · intro x
    rw [← stack_univ]
    exact count_split R x _ (fun _ _ => Set.mem_univ _) fun _ =>
      ⟨p x 0, rfl, fun _ e => Eq.symm e⟩
  · intro y
    have pair (i : Bool) : ∑ t : Bool, stack (motion (g (i,t)) '' A (i,t)) 1 y = 1 := by
      have h₁ : y ∈ motion (g (i,true)) '' A (i,true) ↔ p y 0 = some (i,true) := by
        simp [g, A]
      have h₂ : y ∈ motion (g (i,false)) '' A (i,false) ↔ p y 0 ≠ some (i,true) := by
        rw [← show (FreeGroup.mk [(i,false)] • p y) 0 = some (i,false) ↔
            p y 0 ≠ some (i,true) by rw [Word.smul_letter]; exact first_push _ _,
          ← he, show FreeGroup.mk [(i,false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv]
        exact ⟨fun ⟨x,hx,h⟩ => by
                  change ρ (FreeGroup.of i) • x = y at h
                  rw [← h, inv_smul_smul]; exact hx,
          fun h => ⟨_, h, smul_inv_smul _ _⟩⟩
      rw [Fintype.sum_bool]
      by_cases h : p y 0 = some (i,true) <;> simp [stack, h₁, h₂, h]
    rw [Fintype.sum_option]
    change stack (motion (1 : Γ) '' U) 1 y +
      ∑ t, stack (motion (g t) '' A t) 1 y = _
    rw [Fintype.sum_prod_type]
    simp_rw [pair]
    simp [stack, height, add_comm]

end Paper5.Scale
