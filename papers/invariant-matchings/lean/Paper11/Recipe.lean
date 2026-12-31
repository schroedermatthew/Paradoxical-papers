import Paper11.ClopenLoads

/-!
# Paper 11: loads on the joined forest from local data (Sections 8.3 and 8.5)

Both kinds of loads of Section 8 use only the old edges, the edges at the terminals, the first maps between `R` and `J`, the map `α`, the two maps of stage 2, the identity
and the step on `S`, and the identity on the layers. We describe such a load by functions on the pieces, and we compute its sums.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

namespace Frame

variable {p : Par} {S : Frame p}

/-- The data of a load. The functions on `H'_i × P` are used at the old vertices and at the copies of the terminals. -/
structure Recipe (J : S.Join) where
  /-- the old edges -/
  old : ∀ i, Fin (p.d + 1) → (p.kind i).H × S.B.P → ℕ
  /-- the edges at the terminals -/
  dem : ∀ i, (p.kind i).H × S.B.P → ℕ
  /-- the first maps between `R` and `J` -/
  mid : ∀ i, (p.kind i).H × S.B.P → ℕ
  /-- the maps of stage 2, at the vertices of `J` -/
  fan : ∀ i, (p.kind i).H × S.B.P → ℕ
  /-- the map `α` -/
  al : ∀ i, (p.kind i).H × S.B.P → ℕ
  /-- the maps of stage 2, at the vertices of `S` -/
  out : Bool → SSpace S.B (p.Qu false) → ℕ
  /-- the identity on `S` -/
  stay : SSpace S.B (p.Qu false) → ℕ
  /-- the step on `S` -/
  go : SSpace S.B (p.Qu false) → ℕ
  /-- the identity on the layers -/
  kid : Fin (S.L + 1) × S.B.P → ℕ
  old_off : ∀ i (c : (p.kind i).Col) q, Kind.forget q.1 ∉ Kind.act c → old i (c : Fin (p.d + 1)) q = 0
  old_inv : ∀ i (c : (p.kind i).Col) q x, Kind.forget q ∈ Kind.act c → old i (c : Fin (p.d + 1)) (Kind.turnFun c q, x) = old i (c : Fin (p.d + 1)) (q, x)
  al_inv : ∀ z z', J.map .al (S.xx false false z) = S.xx true true z' → al true (S.incl true z') = al false (S.incl false z)
  fan_inv : ∀ e u z, u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec e) → J.two.map e (S.ss (!e) u) = S.xx e e z → fan e (S.incl e z) = out e u

namespace Recipe

variable {J : S.Join} (r : Recipe J)

open Classical in
/-- **The load of a recipe.** -/
noncomputable def load : NN p → S.Y → ℕ
  | .inl (.inl (.old i c)), ⟨.old j, q⟩ => if j = i then r.old j (c : Fin (p.d + 1)) q else 0
  | .inl (.inl (.term i)), ⟨.old j, q⟩ => if j = i ∧ Kind.forget q.1 ∈ (p.kind j).terminals then r.dem j q else 0
  | .inl (.inl (.term i)), ⟨.xx j s, z⟩ => if j = i ∧ s = !i then r.dem j (S.incl j z) else 0
  | .inl (.inl (.rj i)), ⟨.xx j _, z⟩ => if j = i then r.mid j (S.incl j z) else 0
  | .inl (.inl (.ss false)), ⟨.ss _, u⟩ => r.stay u
  | .inl (.inl (.ss true)), ⟨.ss false, u⟩ => r.go u
  | .inl (.inl (.ss true)), ⟨.ss true, u⟩ => r.go ((SSpace.step S.B (p.Qu false)).symm u)
  | .inl (.inl (.kk false)), ⟨.kk _, q⟩ => r.kid q
  | .inl (.inr e), ⟨.xx j s, z⟩ => if j = e ∧ s = e then r.fan j (S.incl j z) else 0
  | .inl (.inr e), ⟨.ss s, u⟩ => if s = !e ∧ u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec e) then r.out e u else 0
  | .inr .al, ⟨.xx j s, z⟩ => if s = j then r.al j (S.incl j z) else 0
  | _, _ => 0

/-! ### The values -/

theorem load_old (i : Bool) (c : (p.kind i).Col) (q : (p.kind i).H × S.B.P) : r.load (.inl (.inl (.old i c))) (S.old i q) = r.old i (c : Fin (p.d + 1)) q :=
  ite_eq_left rfl

theorem load_term_old {i : Bool} {q : (p.kind i).H × S.B.P} (hq : Kind.forget q.1 ∈ (p.kind i).terminals) :
    r.load (.inl (.inl (.term i))) (S.old i q) = r.dem i q := ite_eq_left ⟨rfl, hq⟩

theorem load_term_R (i : Bool) (z : p.Th i × S.B.P) : r.load (.inl (.inl (.term i))) (S.xx i (!i) z) = r.dem i (S.incl i z) := ite_eq_left ⟨rfl, rfl⟩

theorem load_rj (i s : Bool) (z : p.Th i × S.B.P) : r.load (.inl (.inl (.rj i))) (S.xx i s z) = r.mid i (S.incl i z) := ite_eq_left rfl

theorem load_fan_J (e : Bool) (z : p.Th e × S.B.P) : r.load (.inl (.inr e)) (S.xx e e z) = r.fan e (S.incl e z) := ite_eq_left ⟨rfl, rfl⟩

theorem load_fan_S {e : Bool} {u : SSpace S.B (p.Qu false)} (hu : u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec e)) :
    r.load (.inl (.inr e)) (S.ss (!e) u) = r.out e u := ite_eq_left ⟨rfl, hu⟩

theorem load_al (i : Bool) (z : p.Th i × S.B.P) : r.load (.inr .al) (S.xx i i z) = r.al i (S.incl i z) := ite_eq_left rfl

theorem load_stay (s : Bool) (u : SSpace S.B (p.Qu false)) : r.load (.inl (.inl (.ss false))) (S.ss s u) = r.stay u := rfl
theorem load_go (u : SSpace S.B (p.Qu false)) : r.load (.inl (.inl (.ss true))) (S.ss false u) = r.go u := rfl
theorem load_go' (u : SSpace S.B (p.Qu false)) : r.load (.inl (.inl (.ss true))) (S.ss true u) = r.go ((SSpace.step S.B (p.Qu false)).symm u) := rfl
theorem load_kid (s : Bool) (q : Fin (S.L + 1) × S.B.P) : r.load (.inl (.inl (.kk false))) (S.kk s q) = r.kid q := rfl

/-- The load vanishes where an edge is absent. -/
theorem load_off : ∀ n, ∀ y ∉ J.sys.act n, r.load n y = 0
  | .inl (.inl (.old i c)), ⟨.old j, q⟩, h => by
    by_cases hj : j = i
    · subst hj
      exact (r.load_old j c q).trans (r.old_off j c q fun h' => h ⟨q, h', rfl⟩)
    · exact ite_eq_right hj
  | .inl (.inl (.old _ _)), ⟨.xx _ _, _⟩, _ => rfl
  | .inl (.inl (.old _ _)), ⟨.ss _, _⟩, _ => rfl
  | .inl (.inl (.old _ _)), ⟨.kk _, _⟩, _ => rfl
  | .inl (.inl (.term i)), ⟨.old j, q⟩, h => ite_eq_right fun ⟨h1, h2⟩ => h (by subst h1; exact S.act_old.2 (Or.inr ⟨rfl, h2⟩))
  | .inl (.inl (.term i)), ⟨.xx j s, z⟩, h => ite_eq_right fun ⟨h1, h2⟩ => h (by subst h1; exact S.act_xx.2 (Or.inl ⟨rfl, h2⟩))
  | .inl (.inl (.term _)), ⟨.ss _, _⟩, _ => rfl
  | .inl (.inl (.term _)), ⟨.kk _, _⟩, _ => rfl
  | .inl (.inl (.rj _)), ⟨.old _, _⟩, _ => rfl
  | .inl (.inl (.rj i)), ⟨.xx j s, z⟩, h => ite_eq_right fun h1 => h (by subst h1; exact S.act_xx.2 (Or.inr rfl))
  | .inl (.inl (.rj _)), ⟨.ss _, _⟩, _ => rfl
  | .inl (.inl (.rj _)), ⟨.kk _, _⟩, _ => rfl
  | .inl (.inl (.ss false)), ⟨.old _, _⟩, _ => rfl
  | .inl (.inl (.ss false)), ⟨.xx _ _, _⟩, _ => rfl
  | .inl (.inl (.ss false)), ⟨.ss _, _⟩, h => absurd (S.act_ss.2 ⟨false, rfl⟩) h
  | .inl (.inl (.ss false)), ⟨.kk _, _⟩, _ => rfl
  | .inl (.inl (.ss true)), ⟨.old _, _⟩, _ => rfl
  | .inl (.inl (.ss true)), ⟨.xx _ _, _⟩, _ => rfl
  | .inl (.inl (.ss true)), ⟨.ss _, _⟩, h => absurd (S.act_ss.2 ⟨true, rfl⟩) h
  | .inl (.inl (.ss true)), ⟨.kk _, _⟩, _ => rfl
  | .inl (.inl (.kk false)), ⟨.old _, _⟩, _ => rfl
  | .inl (.inl (.kk false)), ⟨.xx _ _, _⟩, _ => rfl
  | .inl (.inl (.kk false)), ⟨.ss _, _⟩, _ => rfl
  | .inl (.inl (.kk false)), ⟨.kk _, _⟩, h => absurd (S.act_kk.2 ⟨false, rfl⟩) h
  | .inl (.inl (.kk true)), _, _ => rfl
  | .inl (.inr _), ⟨.old _, _⟩, _ => rfl
  | .inl (.inr e), ⟨.xx j s, z⟩, h => ite_eq_right fun h1 => h (J.act2_xx.2 h1)
  | .inl (.inr e), ⟨.ss s, u⟩, h => ite_eq_right fun h1 => h (J.act2_ss.2 h1)
  | .inl (.inr _), ⟨.kk _, _⟩, _ => rfl
  | .inr (.rj _ _), _, _ => rfl
  | .inr (.ss _), _, _ => rfl
  | .inr (.kk _), _, _ => rfl
  | .inr (.rs _), _, _ => rfl
  | .inr (.ks _), _, _ => rfl
  | .inr .al, ⟨.old _, _⟩, _ => rfl
  | .inr .al, ⟨.xx j s, z⟩, h => ite_eq_right fun h1 => h (J.act3_xx.2 (Or.inr (Or.inr ⟨rfl, h1⟩)))
  | .inr .al, ⟨.ss _, _⟩, _ => rfl
  | .inr .al, ⟨.kk _, _⟩, _ => rfl

theorem inv_old (i : Bool) (c : (p.kind i).Col) : ∀ y ∈ S.one.act (.old i c), r.load (.inl (.inl (.old i c))) (S.one.t (.old i c) y) = r.load (.inl (.inl (.old i c))) y := by
  rintro _ ⟨⟨q, x⟩, hq, rfl⟩
  rw [one_old, load_old, load_old, r.old_inv i c q x hq]

theorem inv_term (i : Bool) : ∀ y ∈ S.one.act (.term i), r.load (.inl (.inl (.term i))) (S.one.t (.term i) y) = r.load (.inl (.inl (.term i))) y := by
  have h1 : ∀ (q : p.Th i) (x : S.B.P), r.load (.inl (.inl (.term i))) (S.old i (q.1, x)) = r.dem i (q.1, x) := fun q x => r.load_term_old (q := (q.1, x)) q.2
  have h2 : ∀ (q : p.Th i) (x : S.B.P), r.load (.inl (.inl (.term i))) (S.xx i (!i) (q, x)) = r.dem i (q.1, x) := fun q x => r.load_term_R i (q, x)
  rintro _ (⟨⟨q, x⟩, rfl⟩ | ⟨⟨q, x⟩, rfl⟩)
  · have h3 : (S.old i ∘ S.incl i) (q, x) = S.old i (q.1, x) := rfl
    rw [h3, one_term, h1, h2]
  · rw [one_term', h1, h2]

theorem inv_rj (i : Bool) : ∀ y ∈ S.one.act (.rj i), r.load (.inl (.inl (.rj i))) (S.one.t (.rj i) y) = r.load (.inl (.inl (.rj i))) y := by
  rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · rw [one_rj, load_rj, load_rj]
  · rw [one_rj', load_rj, load_rj]

theorem inv_ss (b : Bool) : ∀ y ∈ S.one.act (.ss b), r.load (.inl (.inl (.ss b))) (S.one.t (.ss b) y) = r.load (.inl (.inl (.ss b))) y := by
  rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩) <;> cases b
  · rw [one_ss, load_stay, load_stay, show S.turnS false u = u from rfl]
  · rw [one_ss, load_go', load_go, show S.turnS true = SSpace.step S.B (p.Qu false) from rfl, Homeomorph.symm_apply_apply]
  · rw [show (S.ss true ∘ S.turnS false) u = S.ss true u from rfl, one_ss', load_stay, load_stay, show (S.turnS false).symm u = u from rfl]
  · rw [comp_apply, one_ss', load_go', load_go]; rfl

theorem inv_kk (b : Bool) : ∀ y ∈ S.one.act (.kk b), r.load (.inl (.inl (.kk b))) (S.one.t (.kk b) y) = r.load (.inl (.inl (.kk b))) y := by
  cases b
  · rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · rw [one_kk, load_kid, load_kid, show S.stepK false u = u from rfl]
    · rw [show (S.kk true ∘ S.stepK false) u = S.kk true u from rfl, one_kk', load_kid, load_kid, show (S.stepK false).symm u = u from rfl]
  · exact fun _ _ => rfl

/-- The load of an edge of stage 1 is the same at both ends. -/
theorem inv_one : ∀ (n : N1 p), ∀ y ∈ S.one.act n, r.load (.inl (.inl n)) (S.one.t n y) = r.load (.inl (.inl n)) y
  | .old i c => r.inv_old i c
  | .term i => r.inv_term i
  | .rj i => r.inv_rj i
  | .ss b => r.inv_ss b
  | .kk b => r.inv_kk b

/-- The load of an edge of stage 2 is the same at both ends. -/
theorem inv_two (e : Bool) : ∀ y ∈ J.two.sys.act e, r.load (.inl (.inr e)) (J.two.map e y) = r.load (.inl (.inr e)) y := by
  rintro y (hy | hy)
  · obtain ⟨u, hu, rfl⟩ := hy
    have h1 := (J.two.swap e).left (S.ss (!e) u) ⟨u, hu, rfl⟩
    rw [fJ_whole] at h1
    obtain ⟨z, hz⟩ := h1
    have h2 : r.load (.inl (.inr e)) (J.two.map e (S.ss (!e) u)) = r.load (.inl (.inr e)) (S.ss (!e) u) := by
      rw [← hz, load_fan_J, r.fan_inv e u z hu hz.symm, r.load_fan_S hu]
    exact h2
  · rw [fJ_whole] at hy
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨u, hu, hz⟩ := (J.two.swap e).right (S.xx e e z) (by rw [fJ_whole]; exact ⟨z, rfl⟩)
    have hz' : S.ss (!e) u = J.two.map e (S.xx e e z) := hz
    have h3 : J.two.map e (S.ss (!e) u) = S.xx e e z := by rw [hz', (J.two.swap e).invol]
    rw [← hz', load_fan_J, r.fan_inv e u z hu h3, r.load_fan_S hu]

/-- The load of `α` is the same at both ends. -/
theorem inv_al : ∀ y ∈ J.sys3.act .al, r.load (.inr .al) (J.map .al y) = r.load (.inr .al) y := by
  rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · obtain ⟨z', hz⟩ := (J.swap .al).left (S.xx false false z) ⟨z, rfl⟩
    rw [← hz, load_al, load_al, r.al_inv z z' hz.symm]
  · obtain ⟨z', hz⟩ := (J.swap .al).right (S.xx true true z) ⟨z, rfl⟩
    have h3 : J.map .al (S.xx false false z') = S.xx true true z := by rw [hz, (J.swap .al).invol]
    rw [← hz, load_al, load_al, r.al_inv z' z h3]

/-- **The data give a load.** -/
theorem isLoad : IsLoad J.sys r.load where
  off := r.load_off
  inv
    | .inl (.inl n) => r.inv_one n
    | .inl (.inr e) => r.inv_two e
    | .inr (.rj _ _) => fun _ _ => rfl
    | .inr (.ss _) => fun _ _ => rfl
    | .inr (.kk _) => fun _ _ => rfl
    | .inr (.rs _) => fun _ _ => rfl
    | .inr (.ks _) => fun _ _ => rfl
    | .inr .al => r.inv_al

/-! ### The sums -/

theorem sum_old_term {i : Bool} {q : (p.kind i).H × S.B.P} (hq : Kind.forget q.1 ∈ (p.kind i).terminals) :
    ∑ n, r.load n (S.old i q) = ∑ c : Fin (p.d + 1), r.old i c q + r.dem i q := by
  rw [J.sum_at_old fun n hn => r.load_off n _ hn, r.load_term_old hq]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => r.load_old i c q) rfl

theorem sum_old_other {i : Bool} {q : (p.kind i).H × S.B.P} (hq : Kind.forget q.1 ∉ (p.kind i).terminals) :
    ∑ n, r.load n (S.old i q) = ∑ c : Fin (p.d + 1), r.old i c q := by
  rw [J.sum_at_old fun n hn => r.load_off n _ hn, show r.load (.inl (.inl (.term i))) (S.old i q) = 0 from ite_eq_right fun h => hq h.2, add_zero]
  exact Finset.sum_congr rfl fun c _ => r.load_old i c q

theorem sum_R (i : Bool) (z : p.Th i × S.B.P) : ∑ n, r.load n (S.xx i (!i) z) = r.dem i (S.incl i z) + r.mid i (S.incl i z) := by
  rw [J.sum_at_R fun n hn => r.load_off n _ hn, load_term_R, load_rj, sum_zero (g := fun j => r.load (.inr (.rj i j)) (S.xx i (!i) z)) fun j => rfl,
    show r.load (.inr (.rs i)) (S.xx i (!i) z) = 0 from rfl, add_zero, add_zero]

theorem sum_J (i : Bool) (z : p.Th i × S.B.P) : ∑ n, r.load n (S.xx i i z) = r.mid i (S.incl i z) + r.fan i (S.incl i z) + r.al i (S.incl i z) := by
  rw [J.sum_at_J fun n hn => r.load_off n _ hn, load_rj, load_fan_J, load_al, sum_zero (g := fun j => r.load (.inr (.rj i j)) (S.xx i i z)) fun j => rfl, add_zero]

theorem sum_S (s : Bool) (u : SSpace S.B (p.Qu false)) : ∑ n, r.load n (S.ss s u) = r.stay u + (if s then r.go ((SSpace.step S.B (p.Qu false)).symm u) else r.go u) +
    r.load (.inl (.inr (!s))) (S.ss s u) := by
  rw [J.sum_at_S fun n hn => r.load_off n _ hn, sum_zero (g := fun j => r.load (.inr (.ss j)) (S.ss s u)) fun j => rfl, Fintype.sum_bool,
    show r.load (.inr (.rs s)) (S.ss s u) = 0 from rfl, show r.load (.inr (.ks s)) (S.ss s u) = 0 from rfl]
  cases s
  · change r.go u + r.stay u + 0 + _ + (0 + 0) = r.stay u + r.go u + _
    ring
  · change r.go _ + r.stay u + 0 + _ + (0 + 0) = r.stay u + r.go _ + _
    ring

theorem sum_K (s : Bool) (q : Fin (S.L + 1) × S.B.P) : ∑ n, r.load n (S.kk s q) = r.kid q := by
  rw [J.sum_at_K fun n hn => r.load_off n _ hn, sum_zero (g := fun j => r.load (.inr (.kk j)) (S.kk s q)) fun j => rfl, Fintype.sum_bool,
    show r.load (.inr (.ks (!s))) (S.kk s q) = 0 from rfl]
  change 0 + r.kid q + 0 + 0 = _
  ring

open Classical in
/-- The load of the edge of stage 2 at a vertex of `S^s`. -/
theorem load_two (s : Bool) (u : SSpace S.B (p.Qu false)) :
    r.load (.inl (.inr (!s))) (S.ss s u) = if u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec (!s)) then r.out (!s) u else 0 := by
  by_cases h : u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec (!s))
  · rw [ite_eq_left h]; exact ite_eq_left ⟨(Bool.not_not s).symm, h⟩
  · rw [ite_eq_right h]; exact ite_eq_right fun h' => h h'.2

end Recipe

end Frame

end Paper11
