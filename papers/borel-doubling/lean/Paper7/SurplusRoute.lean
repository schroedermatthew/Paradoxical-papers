import Paper7.SurplusIndex

/-!
# Paper 7, §2.2. The surplus-arrow injection

Start with unbounded natural-number slot indices. The inverse below recovers
both the source and index for every slot sent, including a slot left in place.
When the departure count is uniformly bounded by n and strictly exceeds the
arrival count, the first n+1 positions land among the first n positions.
-/

noncomputable section
open Classical

namespace Paper7.Flow

variable {G X : Type} [Group G] [MulAction G X] {m : ℕ}
    (s : Fin m → G) (a : Fin m → X → ℕ)

def departures (x : X) (i : Fin m) : ℕ := a i x

def arrivals (x : X) (i : Fin m) : ℕ := a i ((s i)⁻¹ • x)

/-- An outgoing table, an incoming table and an incoming table at each destination. -/
abbrev Tables (m : ℕ) := (Fin m → ℕ) × (Fin m → ℕ) × (Fin m → Fin m → ℕ)

def tables (x : X) : Tables m :=
  (departures a x, arrivals s a x, fun i => arrivals s a (s i • x))

def sendSlot (v : Tables m × ℕ) : G × ℕ :=
  match dart v.1.1 v.2 with
  | some (i,k) => (s i, position (v.1.2.2 i) i k)
  | none => (1, (∑ i, v.1.2.1 i) + (v.2 - ∑ i, v.1.1 i))

def raw (x : X) (t : ℕ) := sendSlot s (tables s a x,t)

theorem raw_some {x : X} {i : Fin m} {k t : ℕ}
    (h : dart (departures a x) t = some (i,k)) :
    raw s a x t = (s i, position (arrivals s a (s i • x)) i k) := by
  simp only [raw, sendSlot, tables, h]

theorem raw_none {x : X} {t : ℕ} (h : (∑ i, departures a x i) ≤ t) :
    raw s a x t = (1, (∑ i, arrivals s a x i) + (t - ∑ i, departures a x i)) := by
  simp only [raw, sendSlot, tables, dart_none.mpr h]

def undo (y : X) (u : ℕ) : X × ℕ :=
  match dart (arrivals s a y) u with
  | some (i,k) =>
    let x := (s i)⁻¹ • y
    (x, position (departures a x) i k)
  | none => (y, (∑ i, departures a y i) + (u - ∑ i, arrivals s a y i))

/-- The same label and copy can be read back on arrival. -/
theorem undo_raw (x : X) (t : ℕ) :
    undo s a ((raw s a x t).1 • x) (raw s a x t).2 = (x,t) := by
  by_cases ht : t < ∑ i, departures a x i
  · obtain ⟨i,k,he,hk,hp⟩ := dart_some ht
    have ha : k < arrivals s a (s i • x) i := by simpa [arrivals, departures] using hk
    rw [raw_some s a he]
    simp only [undo, dart_position ha, inv_smul_smul, hp]
  · have h := not_lt.mp ht
    have he : (∑ i, arrivals s a x i) ≤
        (∑ i, arrivals s a x i) + (t - ∑ i, departures a x i) := Nat.le_add_right _ _
    rw [raw_none s a h]
    simp only [one_smul, undo, dart_none.mpr he, Nat.add_sub_cancel_left, Nat.add_sub_of_le h]

theorem raw_finite : (Set.range (fun x : X × ℕ => (raw s a x.1 x.2).1)).Finite := by
  refine ((Set.finite_range s).insert 1).subset ?_
  rintro _ ⟨⟨x,t⟩,rfl⟩
  change (raw s a x t).1 ∈ _
  by_cases ht : t < ∑ i, departures a x i
  · obtain ⟨i,k,he,_,_⟩ := dart_some ht
    rw [raw_some s a he]
    exact Or.inr ⟨i,rfl⟩
  · rw [raw_none s a (not_lt.mp ht)]
    exact Or.inl rfl

section Bounded

variable {n : ℕ} (hb : ∀ x, (∑ i, departures a x i) ≤ n)
    (hs : ∀ x, (∑ i, arrivals s a x i) < ∑ i, departures a x i)

include hb hs in
theorem raw_lt (x : X) (t : Fin (n+1)) : (raw s a x t.val).2 < n := by
  by_cases ht : t.val < ∑ i, departures a x i
  · obtain ⟨i,k,he,hk,_⟩ := dart_some ht
    have ha : k < arrivals s a (s i • x) i := by simpa [arrivals, departures] using hk
    rw [raw_some s a he]
    exact lt_trans (position_lt ha) (lt_of_lt_of_le (hs _) (hb _))
  · rw [raw_none s a (not_lt.mp ht)]
    have h := hs x
    dsimp only
    omega

def packingCode : Code G X (n+1) n := fun p =>
  ((raw s a p.1 p.2.val).1, ⟨(raw s a p.1 p.2.val).2, raw_lt s a hb hs p.1 p.2⟩)

theorem packingCode_finite : (Set.range (packingCode s a hb hs)).Finite := by
  refine ((raw_finite s a).prod (Set.finite_univ (α := Fin n))).subset ?_
  rintro _ ⟨p,rfl⟩
  exact ⟨⟨(p.1,p.2.val),rfl⟩,Set.mem_univ _⟩

theorem packingCode_injective : Function.Injective (dispatch (packingCode s a hb hs)) := by
  rintro ⟨x,t⟩ ⟨y,u⟩ h
  have he := congrArg (fun p : X × Fin n => undo s a p.1 p.2.val) h
  change undo s a ((raw s a x t.val).1 • x) (raw s a x t.val).2 =
    undo s a ((raw s a y u.val).1 • y) (raw s a y u.val).2 at he
  rw [undo_raw, undo_raw] at he
  exact Prod.ext (congrArg (Prod.fst (β := ℕ)) he) (Fin.ext (congrArg Prod.snd he))

end Bounded
end Paper7.Flow

