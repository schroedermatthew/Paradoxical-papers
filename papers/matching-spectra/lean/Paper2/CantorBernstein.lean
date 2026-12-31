import Paper2.Portion
noncomputable section
open Classical Filter Topology

namespace Paper2.Graph
variable {V I : Type*} [TopologicalSpace V] [Fintype I] {G : Graph V I}
  {a b : V → I → ℕ} {k : ℕ}

theorem incoming_stable (G : Graph V I) (a : V → I → ℕ) {s : ℕ → V → ℕ} {l : V → ℕ}
    (h : ∀ x, ∀ᶠ n in atTop, s n x = l x) (x : V) :
    ∀ᶠ n in atTop, G.incoming a (s n) x = G.incoming a l x := by
  filter_upwards [eventually_all.mpr (fun i => h (G.turn i x))] with n hn
  funext i
  simp only [incoming,hn i]

/-- A monotone iteration of local rules. Every vertex stabilizes even when
there is no common finite stabilization time. -/
theorem fixed_slots (ha : G.Offers G.left a k) (hb : G.Offers G.leftᶜ b k) :
    ∃ l, BaireOne l ∧ (∀ x, l x ≤ k) ∧ G.step a b k l = l := by
  let s : ℕ → V → ℕ := fun n => (G.step a b k)^[n] 0
  have eq (n : ℕ) : s (n+1) = G.step a b k (s n) := Function.iterate_succ_apply' _ _ _
  have hm : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      rw [eq (n+1)]
      exact (eq n).le.trans (G.step_mono a b k ih)
  have bd (n : ℕ) (x : V) : s n x ≤ k := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      rw [eq]
      unfold step
      split
      · exact Nat.sub_le _ _
      next hx => exact (incoming_le ha.toValid _ x).trans (ha.target x hx)
  choose l hl using fun x => stabilizes (s := fun n => s n x) (fun _ _ h => hm h x) (fun n => bd n x)
  refine ⟨l,⟨s,?_,hl⟩,?_,?_⟩
  · intro n
    induction n with
    | zero => exact .const 0
    | succ n ih => rw [eq]; exact G.step_lc ha.lc hb.lc k ih
  · intro x
    obtain ⟨n,hn⟩ := (hl x).exists
    exact hn ▸ bd n x
  · funext x
    have hc : ∀ x, ∀ᶠ n in atTop, k - s n x = k - l x :=
      fun y => (hl y).mono fun _ h => congrArg (k - ·) h
    obtain ⟨n,hn⟩ := ((tendsto_add_atTop_nat 1 |>.eventually (hl x)).and
      ((G.incoming_stable a hl x).and
        (G.incoming_stable b (s := fun n y => k - s n y) (l := fun y => k - l y) hc x))).exists
    obtain ⟨he,h1,h2⟩ := hn
    rw [eq n] at he
    rw [← he]
    simp only [step, h1,h2]

/-- Combine the selected slots on one side with those arriving from the other. -/
def mix (G : Graph V I) (a b : V → I → ℕ) (k : ℕ) (s : V → ℕ) (x : V) :=
  if x ∈ G.left then takeSlots (a x) (s x) + G.incoming b (fun y => k-s y) x
  else G.incoming a s x + takeSlots (b x) (k-s x)

theorem mix_perfect (ha : G.Offers G.left a k) (hb : G.Offers G.leftᶜ b k)
    {s : V → ℕ} (hs : ∀ x, s x ≤ k) (he : G.step a b k s = s) :
    G.Perfect (G.mix a b k s) k := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x i hx
    have z {c : V → I → ℕ} (h : G.Valid c) (n : ℕ) :
        takeSlots (c x) n i = 0 ∧ takeSlots (c (G.turn i x)) n i = 0 :=
      ⟨Nat.eq_zero_of_le_zero ((takeSlots_le _ _ i).trans_eq (h.off _ _ hx)),
       Nat.eq_zero_of_le_zero ((takeSlots_le _ _ i).trans_eq ((h.turn_eq _ _).trans (h.off _ _ hx)))⟩
    unfold mix
    split <;> simp [incoming,(z ha.toValid _).1,(z ha.toValid _).2,
      (z hb.toValid _).1,(z hb.toValid _).2]
  · intro x i hx
    by_cases hl : x ∈ G.left <;> simp [mix, G.changes i x hx, hl, incoming, G.invol]
  · intro x
    have h := congrFun he x
    by_cases hl : x ∈ G.left
    · simp only [step, mix, ite_eq_left hl, Pi.add_apply, Finset.sum_add_distrib,
        takeSlots_total _ ((hs x).trans (ha.source x hl))] at *
      have hle := (incoming_le hb.toValid (fun y => k-s y) x).trans
        (hb.target x (by simpa using hl))
      omega
    · have hle := (Nat.sub_le k (s x)).trans (hb.source x hl)
      simp only [step,mix,ite_eq_right hl, Pi.add_apply, Finset.sum_add_distrib,
        takeSlots_total _ hle] at *
      rw [h,Nat.add_sub_of_le (hs x)]

theorem mix_baire (ha : IsLocallyConstant a) (hb : IsLocallyConstant b)
    (G : Graph V I) (k : ℕ) {s : V → ℕ} (hs : BaireOne s) : BaireOne (G.mix a b k s) := by
  obtain ⟨f,hf,h⟩ := hs
  refine ⟨fun n => G.mix a b k (f n),?_,?_⟩
  · intro n
    have hc := (hf n).comp (fun m => k-m)
    exact lc_if G.left_clopen
      ((ha.comp₂ (hf n) takeSlots).add (G.incoming_lc hb hc))
      ((G.incoming_lc ha (hf n)).add (hb.comp₂ hc takeSlots))
  · intro x
    have hc : ∀ x, ∀ᶠ n in atTop, k - f n x = k - s x :=
      fun y => (h y).mono fun _ e => congrArg (k - ·) e
    filter_upwards [h x, G.incoming_stable a h x,
      G.incoming_stable b (s := fun n y => k - f n y) (l := fun y => k - s y) hc x]
      with n hn h1 h2
    simp only [mix,hn,h1,h2]

theorem baire_of_offers (ha : G.Offers G.left a k) (hb : G.Offers G.leftᶜ b k) :
    k ∈ G.baireSpectrum := by
  obtain ⟨l,hl,hk,he⟩ := fixed_slots ha hb
  exact ⟨_,mix_perfect ha hb hk he,mix_baire ha.lc hb.lc G k hl⟩

end Paper2.Graph
