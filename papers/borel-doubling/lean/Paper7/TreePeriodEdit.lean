import Paper7.TreeSpace

/-! # Paper 7, §13.3. Changing a star beyond a given ball

At the terminal vertex of a live reduced word, replace an incoming color
other than the arrival color by a fresh one. Then complete the labels
outwards using Paper 2's extension operation. Compare even the observations
at words with immediate reversals or absent colors.
-/

noncomputable section
open Classical Paper7.Threshold Paper2.Rooted
open Paper2.Marks (walk)
namespace Paper7.TreeGame
namespace Period
variable {n : ℕ}

theorem different (hn : 2 ≤ n) (s : Star n) (i : Palette n) :
    ∃ u : Star n, u ≠ s ∧ u.out = s.out ∧ (i ∈ s.inc → i ∈ u.inc) := by
  obtain ⟨j,hj,hne⟩ := Finset.exists_mem_ne (s := s.inc) (by rw [s.sizeIn]; omega) i
  have room : (Finset.univ \ (s.inc ∪ s.out)).Nonempty := by
    apply Finset.card_pos.mp
    have h := Finset.le_card_sdiff (s.inc ∪ s.out) Finset.univ
    rw [Finset.card_union_of_disjoint s.sep,s.sizeIn,s.sizeOut,Finset.card_univ] at h
    simp only [Palette,Fintype.card_fin] at h
    omega
  obtain ⟨k,hk⟩ := room
  have hk' := (Finset.mem_sdiff.mp hk).2
  have hki : k ∉ s.inc := fun hi => hk' (Finset.mem_union.mpr (.inl hi))
  have hko : k ∉ s.out := fun ho => hk' (Finset.mem_union.mpr (.inr ho))
  let u : Star n := ⟨insert k (s.inc.erase j), s.out, by
    rw [Finset.card_insert_of_notMem (by simp [hki]),Finset.card_erase_of_mem hj,s.sizeIn]
    omega, s.sizeOut, Finset.disjoint_insert_left.mpr
      ⟨hko,Disjoint.mono_left (Finset.erase_subset _ _) s.sep⟩⟩
  refine ⟨u,?_,rfl,fun hi => Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne.symm,hi⟩)⟩
  intro e
  exact hki (e ▸ (show k ∈ u.inc from Finset.mem_insert_self _ _))

theorem new_star (hn : 2 ≤ n) {s t : Star n × Bool} (i : Palette n)
    (h : (D n).Fits s i t) : ∃ u : Star n × Bool, (D n).Fits s i u ∧ u.1 ≠ t.1 := by
  obtain ⟨u,hu,ho,hi⟩ := different hn t.1 i
  refine ⟨(u,t.2),fits ?_ h.2.2.1,hu⟩
  have he : Opp s.1 i t.1 := h.2.2.2.1
  rcases he with a | a
  · exact .inl ⟨a.1,hi a.2⟩
  · exact .inr ⟨a.1,ho.symm ▸ a.2⟩

private theorem bounded_push (i : Palette n) (v : Position (Palette n)) :
    (Position.push i v).val.length ≤ v.val.length + 1 := by
  obtain ⟨_|⟨j,w⟩,h⟩ := v
  · exact le_rfl
  · by_cases he : i = j <;> simp [Position.push,Position.pushList,he]
    omega

variable [NeZero n] (t : (D n).Tree) (z : List (Palette n)) (s : Star n × Bool)

def labels : List (Palette n) → Star n × Bool
  | [] => (t.val []).1
  | i::w => (D n).child (extend n) i (labels w) (if i::w = z then s else (t.val (i::w)).1)

theorem valid : (D n).ValidLabels (fun w => labels t z s w.val) := by
  apply (D n).valid_of_steps
  intro i w
  rw [labels]
  exact (D n).child_spec _ _ _ _

def edited := (D n).assemble (valid t z s) (fun _ => false)

theorem preserve (w : List (Palette n)) (h : w.length < z.length) :
    labels t z s w = (t.val w).1 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [labels,ite_eq_right (by rintro e; rw [e] at h; omega),ih (by simp at h; omega)]
    by_cases e : (D n).has (t.val w).1 i
    · have a := t.property.1 w i e
      have b := t.property.1 (i::w) i a.1
      have back : t.val (i::i::w) = t.val w := t.property.2.2 w i []
      rw [back] at b
      exact (D n).child_legal (extend n) ⟨e,a.1,a.2.1,a.2.2,b.2.2⟩
    · rw [Rules.child,dite_eq_right e]
      exact congrArg Prod.fst (t.property.2.1 w i [] e).symm

private theorem compare (w : List (Palette n)) (h : w.length < z.length) :
    let p := walk ((D n).advance (fun v => labels t z s v.val)) w Position.root
    p.val.length ≤ w.length ∧ walk (D n).turn p.val t = walk (D n).turn w t := by
  induction w with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons i w ih =>
    let p := walk ((D n).advance (fun v => labels t z s v.val)) w Position.root
    obtain ⟨hlen,he⟩ := ih (by simp at h; omega)
    change p.val.length ≤ w.length at hlen
    change walk (D n).turn p.val t = _ at he
    change let q := (D n).advance (fun v => labels t z s v.val) i p
           q.val.length ≤ (i::w).length ∧
             walk (D n).turn q.val t = (D n).turn i (walk (D n).turn w t)
    dsimp only [List.length_cons,Rules.advance]
    simp only [preserve t z s p.val (by simp at h; omega),← (D n).star_at]
    rw [← he]
    split
    · exact ⟨(bounded_push i p).trans (Nat.succ_le_succ hlen),(D n).push_walk _ _ _⟩
    · exact ⟨by omega,((D n).absent _ _ ‹_›).symm⟩

theorem unchanged (w : List (Palette n)) (h : w.length < z.length) :
    ((edited t z s).val w).1 = (t.val w).1 := by
  let p := walk ((D n).advance (fun v => labels t z s v.val)) w Position.root
  have cmp := compare t z s w h
  change labels t z s p.val = (t.val w).1
  rw [preserve t z s p.val (lt_of_le_of_lt cmp.1 h),← (D n).star_at,cmp.2,(D n).star_at]

theorem live_edited (w : List (Palette n)) (h : w.length ≤ z.length)
    (hl : Live (D n).turn t w) : Live (D n).turn (edited t z s) w := by
  induction w with
  | nil => trivial
  | cons i w ih =>
    have hs : w.length < z.length := h
    refine ⟨ih hs.le hl.1,((D n).turn_ne_iff _ _).mpr ?_⟩
    have e := ((D n).turn_ne_iff _ _).mp hl.2
    change (D n).has ((D n).star (walk (D n).turn w t)) i at e
    change (D n).has ((D n).star (walk (D n).turn w (edited t z s))) i
    rw [(D n).star_at,unchanged t z s w hs,← (D n).star_at]
    exact e

omit [NeZero n] in
theorem modify (hn : 2 ≤ n) (hne : z ≠ []) (hp : Path (D n).turn t z) :
    ∃ y : (D n).Tree, (∀ u : List (Palette n), u.length < z.length → (y.val u).1 = (t.val u).1) ∧
      observe y z ≠ observe t z := by
  let : NeZero n := ⟨by omega⟩
  cases z with
  | nil => exact (hne rfl).elim
  | cons i w =>
    obtain ⟨u,hu,hd⟩ := new_star hn i ((D n).fits_at hp.1)
    refine ⟨edited t (i::w) u,unchanged _ _ _,?_⟩
    unfold observe edited
    rw [(D n).assembled_get _ _ _ hp.2 (live_edited t (i::w) u _ le_rfl hp.1)]
    change (labels t (i::w) u (i::w)).1 ≠ _
    rw [labels,ite_eq_left rfl,preserve t _ _ w (by simp),(D n).child_legal _ hu]
    exact hd

end Period
end Paper7.TreeGame
