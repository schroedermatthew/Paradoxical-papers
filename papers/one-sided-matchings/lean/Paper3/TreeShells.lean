import Paper3.BareTree
import Paper3.RWordDist

/-!
# Paper 3, §3.2 & Appendix A.2: Shell bounds and distance-ball cardinality

Proves `card_present_ball_lt_palette`: in any valid bare tree, the number of present vertices
at positive distance at most `j` from a vertex is strictly less than `RWord.paletteSize d j`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace TreeSpec

variable {d : ℕ} (spec : TreeSpec d)

/-- Helper shells around `u` in `x : BareTree spec` (vertices at exact distance `a` from `u`). -/
def shellStep (spec : TreeSpec d) (x : BareTree spec) (A prev : Finset (RWord spec.Col)) : Finset (RWord spec.Col) :=
  A.biUnion fun v =>
    (Finset.univ.filter fun c : spec.Col => (x.1 (v.neighbor c)).1 = true ∧ v.neighbor c ∉ prev).image
      (fun c => v.neighbor c)

def shellAux (spec : TreeSpec d) (x : BareTree spec) (u : RWord spec.Col) : ℕ → Finset (RWord spec.Col)
  | 0 => {u}
  | 1 => (Finset.univ.filter fun c : spec.Col => (x.1 (u.neighbor c)).1 = true).image (fun c => u.neighbor c)
  | a + 2 => shellStep spec x (shellAux spec x u (a + 1)) (shellAux spec x u a)

/-- Counting bound: in any valid `BareTree spec`, at most `d * ∑ a < r, (d - 1)^a` present
vertices `v` lie at positive distance `≤ r` from a present vertex `u` (§3.2). -/
theorem card_present_ball_lt_palette (x : BareTree spec) (u : RWord spec.Col)
    (hu : (x.1 u).1 = true) (r : ℕ) :
    ∃ S : Finset (RWord spec.Col),
      (∀ v : RWord spec.Col, (x.1 v).1 = true → 0 < RWord.dist u v → RWord.dist u v ≤ r → v ∈ S) ∧
      S.card < RWord.paletteSize d r := by
  have hdeg_le : ∀ v : RWord spec.Col, (x.1 v).1 = true →
      (Finset.univ.filter fun c : spec.Col => (x.1 (v.neighbor c)).1 = true).card ≤ d := by
    intro v hv
    have hs := x.2.2.2.2.2 v hv
    have hd := (spec.star_deg _ hs).2
    have hEq : (Finset.univ.filter fun c : spec.Col => (x.1 (v.neighbor c)).1 = true) =
        (Finset.univ.filter fun c : spec.Col => ((spec.bareStarAt x.1 v).2 c).isRight) := by
      refine Finset.filter_congr fun c _ => ?_
      simp only [bareStarAt]
      by_cases h : (x.1 (v.neighbor c)).1 = true <;> simp [h]
    rw [hEq]; exact hd
  have hshell_pres : ∀ a, ∀ v ∈ shellAux spec x u a, (x.1 v).1 = true := by
    intro a
    induction a with
    | zero => intro v hv; simp [shellAux] at hv; subst hv; exact hu
    | succ a ih =>
      cases a with
      | zero =>
        intro v hv
        simp only [shellAux, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨c, hc, rfl⟩ := hv; exact hc
      | succ a =>
        intro v hv
        simp only [shellAux, shellStep, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hv
        obtain ⟨w, _, c, ⟨hc, _⟩, rfl⟩ := hv; exact hc
  have hshell_dist : ∀ a, ∀ v, (x.1 v).1 = true → RWord.dist u v = a → v ∈ spec.shellAux x u a := by
    intro a
    induction a with
    | zero =>
      intro v _ hd0
      have heq : u = v := (RWord.dist_eq_zero_iff u v).mp hd0
      subst heq; simp [shellAux]
    | succ a ih =>
      intro v hv hda
      have hex_step : ∃ c : spec.Col, (x.1 (v.neighbor c)).1 = true ∧ RWord.dist u (v.neighbor c) = a := by
        have hlt1 := RWord.lcp_le_left u.1 v.1
        have hlt2 := RWord.lcp_le_right u.1 v.1
        by_cases hvgt : RWord.lcp u.1 v.1 < v.1.length
        · have hvne : v ≠ RWord.nil := by
            intro h; rw [h] at hvgt; simp [RWord.nil] at hvgt
          have hrev_ne : v.1.reverse ≠ [] := by
            intro h; exact hvne (Subtype.ext (List.reverse_eq_nil_iff.mp h))
          obtain ⟨c, tail, htail⟩ := List.exists_cons_of_ne_nil hrev_ne
          have hveq : v.1 = tail.reverse ++ [c] := by
            have := congrArg List.reverse htail; simpa using this
          have hnb : v.neighbor c = v.parent := by
            ext; simp [RWord.neighbor, RWord.neighborList, RWord.stepList, RWord.parent, hveq]
          refine ⟨c, ?_, ?_⟩
          · rw [hnb]; exact x.2.2.2.1 v hvne hv
          · have hlcp_eq : ∀ p q : List spec.Col, ∀ z : spec.Col,
                RWord.lcp p (q ++ [z]) < (q ++ [z]).length → RWord.lcp p q = RWord.lcp p (q ++ [z]) := by
              intro p q z
              induction p generalizing q with
              | nil => intro _; simp [RWord.lcp]
              | cons a as ihp =>
                cases q with
                | nil =>
                  intro hlt
                  simp only [List.nil_append, List.length_singleton, RWord.lcp] at hlt ⊢
                  split_ifs at hlt ⊢ with h
                  · omega
                  · rfl
                | cons b bs =>
                  intro hlt
                  simp only [List.cons_append, List.length_cons, RWord.lcp] at hlt ⊢
                  split_ifs at hlt ⊢ with h
                  · have := ihp bs (by omega); omega
                  · rfl
            have hpeq : v.parent.1 = tail.reverse := by simp [RWord.parent, hveq]
            have hlc : RWord.lcp u.1 v.parent.1 = RWord.lcp u.1 v.1 := by
              rw [hpeq, hveq]; exact hlcp_eq u.1 tail.reverse c (by rw [← hveq]; exact hvgt)
            rw [hnb]
            simp only [RWord.dist] at hda ⊢
            rw [hlc, RWord.parent_length]; omega
        · have hlcp_eq : RWord.lcp u.1 v.1 = v.1.length := by omega
          have hpref_uv : v.1 <+: u.1 := by
            have hgen : ∀ p q : List spec.Col, RWord.lcp p q = q.length → q <+: p := by
              intro p q
              induction p generalizing q with
              | nil =>
                intro h; cases q with
                | nil => exact List.nil_prefix
                | cons _ _ => simp [RWord.lcp] at h
              | cons a as ihp =>
                cases q with
                | nil => intro _; exact List.nil_prefix
                | cons b bs =>
                  intro h
                  simp only [RWord.lcp, List.length_cons] at h
                  by_cases hab : a = b
                  · subst hab
                    simp only [↓reduceIte] at h
                    exact List.cons_prefix_cons.mpr ⟨rfl, ihp bs (by omega)⟩
                  · simp [hab] at h
            exact hgen u.1 v.1 hlcp_eq
          obtain ⟨suff, hsuff⟩ := hpref_uv
          have hsuff_ne : suff ≠ [] := by
            intro h; subst h; simp only [List.append_nil] at hsuff
            have : u = v := Subtype.ext hsuff.symm
            rw [this, RWord.dist_self] at hda; exact absurd hda (by omega)
          obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hsuff_ne
          have hvc_pref : v.1 ++ [c] <+: u.1 := ⟨rest, by simpa [List.append_assoc] using hsuff⟩
          have hnb_eq : (v.neighbor c).1 = v.1 ++ [c] := by
            cases hrev : v.1.reverse with
            | nil =>
              have hv0 : v.1 = [] := List.reverse_eq_nil_iff.mp hrev
              simp [RWord.neighbor, RWord.neighborList, hv0, RWord.stepList]
            | cons last tail =>
              have hv1 : v.1 = tail.reverse ++ [last] := by
                have := congrArg List.reverse hrev; simpa using this
              have hne : c ≠ last := by
                have hchain := u.2
                rw [← hsuff, hv1, List.append_assoc] at hchain
                have hsub := (List.isChain_append.mp hchain).2.1
                have h2 := (List.isChain_cons_cons.mp hsub).1
                exact h2.symm
              simp [RWord.neighbor, RWord.neighborList, hv1, RWord.stepList, hne]
          have hpres_pref : ∀ (w₁ w₂ : RWord spec.Col), w₁.1 <+: w₂.1 → (x.1 w₂).1 = true → (x.1 w₁).1 = true := by
            intro w₁ w₂
            induction hdiff : w₂.1.length - w₁.1.length generalizing w₂ with
            | zero =>
              intro hp hw2
              obtain ⟨t, ht⟩ := hp
              have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
                have := congrArg List.length ht; simp at this; omega)
              subst ht0; simp at ht
              rwa [Subtype.ext ht]
            | succ k ihk =>
              intro hp hw2
              have hne2 : w₂ ≠ RWord.nil := by
                intro h; rw [h] at hdiff; simp [RWord.nil] at hdiff
              obtain ⟨t, ht⟩ := hp
              have htne : t ≠ [] := by
                intro h; subst h; simp at ht; rw [← ht] at hdiff; omega
              have hp' : w₁.1 <+: w₂.parent.1 := by
                refine ⟨t.dropLast, ?_⟩
                simp only [RWord.parent, ← ht]
                exact (List.dropLast_append_of_ne_nil htne).symm
              have hdiff' : w₂.parent.1.length - w₁.1.length = k := by
                rw [RWord.parent_length]; have := congrArg List.length ht; simp at this; omega
              exact ihk w₂.parent hdiff' hp' (x.2.2.2.1 w₂ hne2 hw2)
          refine ⟨c, hpres_pref (v.neighbor c) u (by rw [hnb_eq]; exact hvc_pref) hu, ?_⟩
          have hlcp2 : RWord.lcp u.1 (v.neighbor c).1 = v.1.length + 1 := by
            have hgen : ∀ p q : List spec.Col, q <+: p → RWord.lcp p q = q.length := by
              intro p q hp
              obtain ⟨t, rfl⟩ := hp
              induction q with
              | nil => cases t <;> simp [RWord.lcp]
              | cons b bs ihq => simp [RWord.lcp, ihq]; omega
            rw [hgen u.1 (v.neighbor c).1 (by rw [hnb_eq]; exact hvc_pref), hnb_eq]
            simp
          simp only [RWord.dist] at hda ⊢
          rw [hlcp_eq] at hda
          rw [hlcp2, hnb_eq]
          simp only [List.length_append, List.length_singleton]
          omega
      obtain ⟨c, hpres_nb, hdist_nb⟩ := hex_step
      have hnb_mem : v.neighbor c ∈ spec.shellAux x u a := ih (v.neighbor c) hpres_nb hdist_nb
      cases a with
      | zero =>
        have heq : v.neighbor c = u := by simpa [shellAux] using hnb_mem
        have hv_eq : v = u.neighbor c := by rw [← heq, RWord.neighbor_invol]
        simp only [shellAux, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨c, hv_eq ▸ hv, hv_eq.symm⟩
      | succ a =>
        simp only [shellAux, shellStep, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨v.neighbor c, hnb_mem, c, ⟨by simpa using hv, ?_⟩, RWord.neighbor_invol v c⟩
        have hshell_le : ∀ b, ∀ w ∈ spec.shellAux x u b, RWord.dist u w ≤ b := by
          intro b
          induction b with
          | zero => intro w hw; simp [shellAux] at hw; subst hw; simp [RWord.dist_self]
          | succ b ihb =>
            cases b with
            | zero =>
              intro w hw
              simp only [shellAux, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              obtain ⟨c', _, rfl⟩ := hw
              rw [RWord.dist_neighbor]
            | succ b =>
              intro w hw
              simp only [shellAux, shellStep, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and] at hw
              obtain ⟨w', hw', c', _, rfl⟩ := hw
              have h1 := ihb w' hw'
              have h2 := RWord.dist_triangle u w' (w'.neighbor c')
              rw [RWord.dist_neighbor] at h2
              omega
        intro hv_in
        rw [RWord.neighbor_invol] at hv_in
        have := hshell_le a v hv_in
        omega
  have hshell_card : ∀ a : ℕ, (spec.shellAux x u (a + 1)).card ≤ d * (d - 1) ^ a := by
    intro a
    induction a with
    | zero =>
      simp only [pow_zero, mul_one, shellAux]
      exact Finset.card_image_le.trans (hdeg_le u hu)
    | succ a ih =>
      simp only [shellAux, shellStep]
      have hpred : ∀ w ∈ spec.shellAux x u (a + 1),
          ∃ c0 : spec.Col, (x.1 (w.neighbor c0)).1 = true ∧ w.neighbor c0 ∈ spec.shellAux x u a := by
        intro w hw
        cases a with
        | zero =>
          simp only [shellAux, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          obtain ⟨c, _, rfl⟩ := hw
          exact ⟨c, by simpa using hu, by simp⟩
        | succ a =>
          simp only [shellAux, shellStep, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hw
          obtain ⟨w', hw', c, _, rfl⟩ := hw
          exact ⟨c, by simpa using hshell_pres (a + 1) w' hw', by simpa using hw'⟩
      have hstep_le : ∀ w ∈ spec.shellAux x u (a + 1),
          ((Finset.univ.filter fun c : spec.Col => (x.1 (w.neighbor c)).1 = true ∧ w.neighbor c ∉ spec.shellAux x u a).image
            (fun c => w.neighbor c)).card ≤ d - 1 := by
        intro w hw
        obtain ⟨c0, hc0_pres, hc0_mem⟩ := hpred w hw
        have hsub : (Finset.univ.filter fun c : spec.Col => (x.1 (w.neighbor c)).1 = true ∧ w.neighbor c ∉ spec.shellAux x u a) ⊆
            (Finset.univ.filter fun c : spec.Col => (x.1 (w.neighbor c)).1 = true).erase c0 := by
          intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hc ⊢
          exact ⟨fun h => hc.2 (h ▸ hc0_mem), hc.1⟩
        have hc0_in : c0 ∈ Finset.univ.filter fun c : spec.Col => (x.1 (w.neighbor c)).1 = true := by
          simp [hc0_pres]
        calc ((Finset.univ.filter fun c : spec.Col => (x.1 (w.neighbor c)).1 = true ∧ w.neighbor c ∉ spec.shellAux x u a).image _).card
            ≤ (Finset.univ.filter fun c : spec.Col => (x.1 (w.neighbor c)).1 = true ∧ w.neighbor c ∉ spec.shellAux x u a).card :=
              Finset.card_image_le
          _ ≤ ((Finset.univ.filter fun c : spec.Col => (x.1 (w.neighbor c)).1 = true).erase c0).card :=
              Finset.card_le_card hsub
          _ = (Finset.univ.filter fun c : spec.Col => (x.1 (w.neighbor c)).1 = true).card - 1 :=
              Finset.card_erase_of_mem hc0_in
          _ ≤ d - 1 := Nat.sub_le_sub_right (hdeg_le w (hshell_pres (a + 1) w hw)) 1
      calc (spec.shellStep x (spec.shellAux x u (a + 1)) (spec.shellAux x u a)).card
          ≤ ∑ w ∈ spec.shellAux x u (a + 1),
              ((Finset.univ.filter fun c : spec.Col => (x.1 (w.neighbor c)).1 = true ∧ w.neighbor c ∉ spec.shellAux x u a).image
                (fun c => w.neighbor c)).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ spec.shellAux x u (a + 1), (d - 1) := Finset.sum_le_sum hstep_le
        _ = (spec.shellAux x u (a + 1)).card * (d - 1) := by simp
        _ ≤ (d * (d - 1) ^ a) * (d - 1) := Nat.mul_le_mul_right (d - 1) ih
        _ = d * (d - 1) ^ (a + 1) := by rw [pow_succ]; ring
  let S : Finset (RWord spec.Col) := (Finset.range r).biUnion fun a => spec.shellAux x u (a + 1)
  refine ⟨S, ?_, ?_⟩
  · intro v hv hpos hle
    have hmem : v ∈ spec.shellAux x u (RWord.dist u v) := hshell_dist (RWord.dist u v) v hv rfl
    refine Finset.mem_biUnion.mpr ⟨RWord.dist u v - 1, Finset.mem_range.mpr (by omega), ?_⟩
    simpa [Nat.sub_add_cancel hpos] using hmem
  · calc S.card
        ≤ ∑ a ∈ Finset.range r, (spec.shellAux x u (a + 1)).card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Finset.range r, d * (d - 1) ^ a := Finset.sum_le_sum fun a _ => hshell_card a
      _ = d * ∑ a ∈ Finset.range r, (d - 1) ^ a := (Finset.mul_sum _ _ _).symm
      _ < RWord.paletteSize d r := by simp [RWord.paletteSize]


end TreeSpec
end Paper3
