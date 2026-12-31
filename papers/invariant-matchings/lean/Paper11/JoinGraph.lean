import Paper11.JoinColors

/-!
# Paper 11: the joined forest as a colored graph, and its degrees (Section 8.1)
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

namespace Frame

variable {p : Par} {S : Frame p} (J : S.Join)

/-! ### Each color is constant along its edges -/

theorem cellCol_of_tag {i s i' s' : Bool} {z : p.Th i × S.B.P} {z' : p.Th i' × S.B.P} (h : S.tag (S.xx i s z) = S.tag (S.xx i' s' z')) :
    S.cellCol (S.xx i s z) = S.cellCol (S.xx i' s' z') := congrArg Prod.fst (Sum.inl.inj (Option.some.inj h))

theorem pieceAt_of_tag {s s' : Bool} {q q' : Fin (S.L + 1) × S.B.P} (h : S.tag (S.kk s q) = S.tag (S.kk s' q')) :
    S.pieceAt (S.kk s q) = S.pieceAt (S.kk s' q') := Sum.inr.inj (Option.some.inj h)

/-- A swap between copies of terminals that respects the cells keeps the missing color. -/
theorem cellCol_swap {i i' s s' : Bool} {τ : S.Y → S.Y} (h : IsSwap (range (S.xx i s)) (range (S.xx i' s')) τ) (ht : ∀ y, S.tag (τ y) = S.tag y) :
    ∀ y ∈ range (S.xx i s) ∪ range (S.xx i' s'), S.cellCol (τ y) = S.cellCol y := by
  rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · obtain ⟨z', h1⟩ := h.left _ ⟨z, rfl⟩
    have h2 := ht (S.xx i s z)
    rw [← h1] at h2 ⊢
    exact cellCol_of_tag h2
  · obtain ⟨z', h1⟩ := h.right _ ⟨z, rfl⟩
    have h2 := ht (S.xx i' s' z)
    rw [← h1] at h2 ⊢
    exact cellCol_of_tag h2

theorem colOf_t : ∀ n, ∀ y ∈ J.sys.act n, S.colOf n (J.sys.t n y) = S.colOf n y
  | .inl (.inl (.old _ _)), _, _ => rfl
  | .inl (.inl (.term i)), y, hy => by
    change S.cellCol (S.one.t (.term i) y) = S.cellCol y
    rcases hy with ⟨⟨q, x⟩, rfl⟩ | ⟨⟨q, x⟩, rfl⟩
    · rw [show (S.old i ∘ S.incl i) (q, x) = S.old i (q.1, x) from rfl, one_term]; rfl
    · rw [one_term']; rfl
  | .inl (.inl (.rj i)), y, hy => by
    change p.rjPal (S.cellCol (S.one.t (.rj i) y)) p.fst = p.rjPal (S.cellCol y) p.fst
    rcases hy with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [one_rj]; rfl
    · rw [one_rj']; rfl
  | .inl (.inl (.ss _)), _, _ => rfl
  | .inl (.inl (.kk false)), y, hy => by
    change S.pal (S.pieceAt (S.one.t (.kk false) y)) p.fst = S.pal (S.pieceAt y) p.fst
    rcases hy with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [one_kk]; rfl
    · rw [show (S.kk true ∘ S.stepK false) z = S.kk true z from rfl, one_kk']; rfl
  | .inl (.inl (.kk true)), _, _ => rfl
  | .inl (.inr _), _, _ => rfl
  | .inr (.rj i j), y, hy => congrArg (fun c => p.rjPal c (p.nxt j)) (cellCol_swap (J.swap (.rj i j)) (J.respects (.rj i j) trivial) y hy)
  | .inr (.ss _), _, _ => rfl
  | .inr (.kk j), y, hy => by
    change S.pal (S.pieceAt (J.map (.kk j) y)) (p.nxt j) = S.pal (S.pieceAt y) (p.nxt j)
    have ht := J.respects (.kk j) trivial y
    rcases hy with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨q', h1⟩ := (J.swap (.kk j)).left _ ⟨q, rfl⟩
      rw [← h1] at ht ⊢
      rw [pieceAt_of_tag ht]
    · obtain ⟨q', h1⟩ := (J.swap (.kk j)).right _ ⟨q, rfl⟩
      rw [← h1] at ht ⊢
      rw [pieceAt_of_tag ht]
  | .inr (.rs _), _, _ => rfl
  | .inr (.ks _), _, _ => rfl
  | .inr .al, y, hy => cellCol_swap (J.swap .al) (J.respects .al trivial) y hy

/-! ### Different edges at a vertex have different colors -/

theorem proper_old {i : Bool} {q : (p.kind i).H × S.B.P} {n m : NN p} (hn : S.old i q ∈ J.sys.act n) (hm : S.old i q ∈ J.sys.act m)
    (h : S.colOf n (S.old i q) = S.colOf m (S.old i q)) : n = m := by
  -- the missing color of a terminal is not the color of an old edge
  have h1 : ∀ c, Kind.forget q.1 ∈ Kind.act c → Kind.forget q.1 ∈ (p.kind i).terminals → S.cellCol (S.old i q) = (c : Fin (p.d + 1)) → False :=
    fun c hc hq h2 => Par.color_absent ((mem_cell_iff hq).2 (Prod.ext h2 rfl)) hc
  have h2 : ∀ n : NN p, S.old i q ∈ J.sys.act n → (∃ c, n = .inl (.inl (.old i c)) ∧ Kind.forget q.1 ∈ Kind.act c) ∨
      (n = .inl (.inl (.term i)) ∧ Kind.forget q.1 ∈ (p.kind i).terminals) := by
    rintro ((n | e) | n) hn
    · rcases S.act_old.1 hn with ⟨c, rfl, hc⟩ | ⟨rfl, hq⟩
      · exact Or.inl ⟨c, rfl, hc⟩
      · exact Or.inr ⟨rfl, hq⟩
    · exact absurd hn J.act2_old
    · exact absurd hn J.act3_old
  rcases h2 n hn with ⟨c, rfl, hc⟩ | ⟨rfl, hq⟩ <;> rcases h2 m hm with ⟨c', rfl, hc'⟩ | ⟨rfl, hq'⟩
  · exact congrArg (fun c => Sum.inl (Sum.inl (N1.old i c))) h
  · exact (h1 c hc hq' h.symm).elim
  · exact (h1 c' hc' hq h).elim
  · rfl

theorem proper_xx {i s : Bool} {z : p.Th i × S.B.P} {n m : NN p} (hn : S.xx i s z ∈ J.sys.act n) (hm : S.xx i s z ∈ J.sys.act m)
    (h : S.colOf n (S.xx i s z) = S.colOf m (S.xx i s z)) : n = m := by
  set y := S.xx i s z with hy
  have hc : S.cellCol y ≠ p.three := cellOf_ne_three z.1.2
  have h2 : ∀ n : NN p, y ∈ J.sys.act n → (∃ j, (n = .inl (.inl (.rj i)) ∧ j = p.fst ∨ ∃ j', n = .inr (.rj i j') ∧ j = p.nxt j') ∧ S.colOf n y = p.rjPal (S.cellCol y) j) ∨
      ((n = .inl (.inl (.term i)) ∧ s = (!i) ∨ n = .inr .al ∧ s = i) ∧ S.colOf n y = S.cellCol y) ∨
      ((n = .inr (.rs i) ∧ s = (!i) ∨ n = .inl (.inr i) ∧ s = i) ∧ S.colOf n y = p.three) := by
    rintro ((n | e) | n) hn
    · rcases S.act_xx.1 hn with ⟨rfl, hs⟩ | rfl
      · exact Or.inr (Or.inl ⟨Or.inl ⟨rfl, hs⟩, rfl⟩)
      · exact Or.inl ⟨p.fst, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · obtain ⟨rfl, hs⟩ := J.act2_xx.1 hn
      exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, hs⟩, rfl⟩)
    · rcases J.act3_xx.1 hn with ⟨j, rfl⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩
      · exact Or.inl ⟨p.nxt j, Or.inr ⟨j, rfl, rfl⟩, rfl⟩
      · exact Or.inr (Or.inr ⟨Or.inl ⟨rfl, hs⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨Or.inr ⟨rfl, hs⟩, rfl⟩)
  have hs : s = (!i) → s = i → False := fun h h' => Bool.not_ne_self i (h.symm.trans h')
  rcases h2 n hn with ⟨j, hj, hcn⟩ | ⟨hj, hcn⟩ | ⟨hj, hcn⟩ <;> rcases h2 m hm with ⟨k, hk, hcm⟩ | ⟨hk, hcm⟩ | ⟨hk, hcm⟩ <;> rw [hcn, hcm] at h
  · have hjk := p.rjPal_inj _ h
    rcases hj with ⟨rfl, hj⟩ | ⟨j', rfl, hj⟩ <;> rcases hk with ⟨rfl, hk⟩ | ⟨k', rfl, hk⟩
    · rfl
    · exact (p.fst_ne_nxt k' (hj.symm.trans (hjk.trans hk))).elim
    · exact (p.fst_ne_nxt j' (hk.symm.trans (hjk.symm.trans hj))).elim
    · rw [p.nxt_inj (hj.symm.trans (hjk.trans hk))]
  · exact (p.rjPal_ne _ _ h).elim
  · exact (p.rjPal_three _ _ h).elim
  · exact (p.rjPal_ne _ _ h.symm).elim
  · rcases hj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · rfl
    · exact (hs hj hk).elim
    · exact (hs hk hj).elim
    · rfl
  · exact (hc h).elim
  · exact (p.rjPal_three _ _ h.symm).elim
  · exact (hc h.symm).elim
  · rcases hj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · rfl
    · exact (hs hj hk).elim
    · exact (hs hk hj).elim
    · rfl

/-- The section of the space `S` over which a joining edge at a vertex of `S^s` lies. -/
def joinSec (s : Bool) : NN p → Option (Fin 3)
  | .inl (.inr _) => some (SSpace.sec (!s))
  | .inr (.rs _) => some (SSpace.sec s)
  | .inr (.ks _) => some 2
  | _ => none

theorem joining_at_S {s : Bool} {u : SSpace S.B (p.Qu false)} {n : NN p} (hn : S.ss s u ∈ J.sys.act n) :
    (∃ j, (∃ b, n = .inl (.inl (.ss b)) ∧ j = p.fst' b) ∨ ∃ j', n = .inr (.ss j') ∧ j = p.nxt' j') ∧ n ≠ .inl (.inr (!s)) ∧ n ≠ .inr (.rs s) ∧ n ≠ .inr (.ks s) ∨
      (n = .inl (.inr (!s)) ∨ n = .inr (.rs s) ∨ n = .inr (.ks s)) ∧ ∃ e, joinSec s n = some e ∧ u.1.1 ∈ D.A e := by
  rcases n with (n | e) | n
  · obtain ⟨b, rfl⟩ := S.act_ss.1 hn
    exact Or.inl ⟨⟨p.fst' b, Or.inl ⟨b, rfl, rfl⟩⟩, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
  · obtain ⟨hs, hu⟩ := J.act2_ss.1 hn
    obtain rfl : e = !s := by rw [hs, Bool.not_not]
    exact Or.inr ⟨Or.inl rfl, _, rfl, SSpace.mem_over.1 hu⟩
  · rcases J.act3_ss.1 hn with ⟨j, rfl⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩
    · exact Or.inl ⟨⟨p.nxt' j, Or.inr ⟨j, rfl, rfl⟩⟩, fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
    · exact Or.inr ⟨Or.inr (Or.inl rfl), _, rfl, SSpace.mem_over.1 hu⟩
    · exact Or.inr ⟨Or.inr (Or.inr rfl), _, rfl, SSpace.mem_over.1 hu⟩

theorem sec_ne (s : Bool) : SSpace.sec (!s) ≠ SSpace.sec s ∧ SSpace.sec s ≠ 2 ∧ SSpace.sec (!s) ≠ 2 := by cases s <;> decide

theorem proper_ss {s : Bool} {u : SSpace S.B (p.Qu false)} {n m : NN p} (hn : S.ss s u ∈ J.sys.act n) (hm : S.ss s u ∈ J.sys.act m)
    (h : S.colOf n (S.ss s u) = S.colOf m (S.ss s u)) : n = m := by
  obtain ⟨h1, h2, h3⟩ := sec_ne s
  have hd : ∀ {e e' : Fin 3}, u.1.1 ∈ D.A e → u.1.1 ∈ D.A e' → e = e' := fun he he' => Eq.trans (Eq.symm he) he'
  rcases joining_at_S J hn with ⟨⟨j, hj⟩, -⟩ | ⟨hj, e, he, hue⟩ <;> rcases joining_at_S J hm with ⟨⟨k, hk⟩, -⟩ | ⟨hk, e', he', hue'⟩
  · have hcj : S.colOf n (S.ss s u) = p.ssPal j := by rcases hj with ⟨b, rfl, rfl⟩ | ⟨j', rfl, rfl⟩ <;> rfl
    have hck : S.colOf m (S.ss s u) = p.ssPal k := by rcases hk with ⟨b, rfl, rfl⟩ | ⟨j', rfl, rfl⟩ <;> rfl
    rw [hcj, hck] at h
    have hjk := p.ssPal_inj h
    rcases hj with ⟨b, rfl, hj⟩ | ⟨j', rfl, hj⟩ <;> rcases hk with ⟨b', rfl, hk⟩ | ⟨k', rfl, hk⟩
    · rw [p.fst'_inj (hj.symm.trans (hjk.trans hk))]
    · exact (p.fst'_ne_nxt' b k' (hj.symm.trans (hjk.trans hk))).elim
    · exact (p.fst'_ne_nxt' b' j' (hk.symm.trans (hjk.symm.trans hj))).elim
    · rw [p.nxt'_inj (hj.symm.trans (hjk.trans hk))]
  · have hcj : S.colOf n (S.ss s u) = p.ssPal j := by rcases hj with ⟨b, rfl, rfl⟩ | ⟨j', rfl, rfl⟩ <;> rfl
    have hck : S.colOf m (S.ss s u) = p.three := by rcases hk with rfl | rfl | rfl <;> rfl
    exact (p.ssPal_three _ (hcj.symm.trans (h.trans hck))).elim
  · have hcj : S.colOf n (S.ss s u) = p.three := by rcases hj with rfl | rfl | rfl <;> rfl
    have hck : S.colOf m (S.ss s u) = p.ssPal k := by rcases hk with ⟨b, rfl, rfl⟩ | ⟨j', rfl, rfl⟩ <;> rfl
    exact (p.ssPal_three _ (hck.symm.trans (h.symm.trans hcj))).elim
  · obtain rfl := hd hue hue'
    have hee : joinSec s n = joinSec s m := he.trans he'.symm
    rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl
    · rfl
    · exact (h1 (Option.some.inj hee)).elim
    · exact (h3 (Option.some.inj hee)).elim
    · exact (h1 (Option.some.inj hee).symm).elim
    · rfl
    · exact (h2 (Option.some.inj hee)).elim
    · exact (h3 (Option.some.inj hee).symm).elim
    · exact (h2 (Option.some.inj hee).symm).elim
    · rfl

theorem proper_kk {s : Bool} {q : Fin (S.L + 1) × S.B.P} {n m : NN p} (hn : S.kk s q ∈ J.sys.act n) (hm : S.kk s q ∈ J.sys.act m)
    (h : S.colOf n (S.kk s q) = S.colOf m (S.kk s q)) : n = m := by
  set y := S.kk s q with hy
  have h2 : ∀ n : NN p, y ∈ J.sys.act n → (∃ j, (n = .inl (.inl (.kk false)) ∧ j = p.fst ∨ ∃ j', n = .inr (.kk j') ∧ j = p.nxt j') ∧
      S.colOf n y = S.pal (S.pc q) j) ∨ n = .inl (.inl (.kk true)) ∨ n = .inr (.ks (!s)) ∧ q.1 = 0 := by
    rintro ((n | e) | n) hn
    · obtain ⟨b, rfl⟩ := S.act_kk.1 hn
      cases b
      · exact Or.inl ⟨p.fst, Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact Or.inr (Or.inl rfl)
    · exact absurd hn J.act2_kk
    · rcases J.act3_kk.1 hn with ⟨j, rfl⟩ | ⟨rfl, hq⟩
      · exact Or.inl ⟨p.nxt j, Or.inr ⟨j, rfl, rfl⟩, rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, hq⟩)
  rcases h2 n hn with ⟨j, hj, hcn⟩ | rfl | ⟨rfl, hq⟩ <;> rcases h2 m hm with ⟨k, hk, hcm⟩ | rfl | ⟨rfl, hq'⟩
  · rw [hcn, hcm] at h
    have hjk := S.pal_inj _ h
    rcases hj with ⟨rfl, hj⟩ | ⟨j', rfl, hj⟩ <;> rcases hk with ⟨rfl, hk⟩ | ⟨k', rfl, hk⟩
    · rfl
    · exact (p.fst_ne_nxt k' (hj.symm.trans (hjk.trans hk))).elim
    · exact (p.fst_ne_nxt j' (hk.symm.trans (hjk.symm.trans hj))).elim
    · rw [p.nxt_inj (hj.symm.trans (hjk.trans hk))]
  · exact (S.pal_star _ _ (hcn.symm.trans h)).elim
  · exact (S.pal_three q _ hq' (hcn.symm.trans h)).elim
  · exact (S.pal_star _ _ (hcm.symm.trans h.symm)).elim
  · rfl
  · exact (p.three_ne_star h.symm).elim
  · exact (S.pal_three q _ hq (hcm.symm.trans h.symm)).elim
  · exact (p.three_ne_star h).elim
  · rfl

/-- **The colors of the joined forest.** -/
noncomputable def Join.paint {S : Frame p} (J : S.Join) : Paint J.sys (Fin (p.d + 1)) where
  side := S.side
  side_lc := IsLocallyConstant.iff_isOpen_fiber.2 fun s => (S.isClopen_side s).2
  changes := J.changes
  col := S.colOf
  col_lc := S.colOf_lc
  col_t := colOf_t J
  proper n m y hn hm h := by
    rcases S.cases_Y y with ⟨i, q, rfl⟩ | ⟨i, s, q, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, w, rfl⟩
    · exact proper_old J hn hm h
    · exact proper_xx J hn hm h
    · exact proper_ss J hn hm h
    · exact proper_kk J hn hm h

end Frame

end Paper11
