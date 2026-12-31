import Paper3.BlockTreeSpec

/-!
# Paper 3, §3.3: Global integer lift of cyclic marked trees

Constructs the global integer lift `liftZAux` along paths from the root of any cyclic tree
and proves `exists_lift_of_cyclic`: leaving presence, vertex types, visible vectors, free bits,
and distance markings unchanged globally while replacing cyclic marks by `KMark.pt (liftZ w)`
produces a valid `(K, L)` tree matching all observations on `ballFinset R`.
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace BlockTreeSpec

variable {d : ℕ} [NeZero d] (spec : BlockTreeSpec d)

/-! ### Lifting a finite ball of a cyclic tree to a `(K, L)` tree (§3.3) -/

private theorem parent_neighbor_of_getLast {Col : Type*} [DecidableEq Col]
    (w : RWord Col) (c : Col) (hc : w.1.getLast? = some c) :
    w.parent.neighbor c = w ∧ w.neighbor c = w.parent := by
  have hne : w.1 ≠ [] := fun h => by simp [h] at hc
  have hrev_ne : w.1.reverse ≠ [] := by simp [hne]
  obtain ⟨a, tail, htail⟩ := List.exists_cons_of_ne_nil hrev_ne
  have hweq : w.1 = tail.reverse ++ [a] := by
    have := congrArg List.reverse htail; simpa using this
  have hac : a = c := by
    have : (tail.reverse ++ [a]).getLast? = some a := by simp
    rw [← hweq, hc] at this; exact (Option.some.inj this).symm
  subst hac
  have hnb : w.neighbor a = w.parent := by
    apply Subtype.ext
    simp [RWord.neighbor, RWord.neighborList, RWord.stepList, RWord.parent, hweq]
  exact ⟨by rw [← hnb, RWord.neighbor_invol], hnb⟩

/-- Recursive integer lift of cyclic marks along paths from the root of `y`. -/
def liftZAux (spec : BlockTreeSpec d) (N : ℕ) (y : TreeSpec.FullTree (spec.cyclicTreeSpec N))
    (baseOf : ∀ w : RWord spec.Col, (y.1.1 w).1 = true → ZMod (2 * N + 1))
    (posOf : ∀ w : RWord spec.Col, (y.1.1 w).1 = true → spec.Col → Fin d) :
    (n : ℕ) → (w : RWord spec.Col) → w.1.length = n → ℤ
  | 0, _, _ => 0
  | 1, w, _ =>
    if hw : (y.1.1 w).1 = true then
      match w.1 with
      | [c] => toSymInt N (baseOf RWord.nil y.2.1.1) + ((posOf RWord.nil y.2.1.1 c).1 : ℤ)
      | _ => 0
    else 0
  | n + 2, w, hl =>
    if hw : (y.1.1 w).1 = true then
      have hne : w ≠ RWord.nil := by
        intro h; rw [h] at hl; simp [RWord.nil] at hl
      have hpar_pres : (y.1.1 w.parent).1 = true := y.2.1.2.2.1 w hne hw
      have hpar_len : w.parent.1.length = n + 1 := by rw [RWord.parent_length, hl]; simp
      match w.1.getLast?, w.parent.1.getLast? with
      | some c, some cIn =>
        liftZAux spec N y baseOf posOf (n + 1) w.parent hpar_len +
          ((posOf w.parent hpar_pres c).1 : ℤ) - ((posOf w.parent hpar_pres cIn).1 : ℤ)
      | _, _ => 0
    else 0

/-- Given a finite clopen partition `part : KMark d → α` with tail cutoff `b` (`b + (R + 1) * (d - 1) < N`,
`d ∣ N`), every cyclic tree `y` admits a `(K, L)` tree `x` agreeing with `y` on `ballFinset R`
in presence, vertex types, `Vis`, `part`-cells of marks, bit 0, all free bits, and all distance marks! -/
theorem exists_lift_of_cyclic {α : Type*} (part : KMark d → α) (b : ℕ)
    (htail : ∀ z : ℤ, (b : ℤ) < |z| → part (KMark.pt z) = part (KMark.lim (tailLabel d z)))
    {N R : ℕ} (hdvd : d ∣ N) (hN : b + (R + 1) * (d - 1) < N)
    (y : TreeSpec.FullTree (spec.cyclicTreeSpec N)) :
    ∃ x : TreeSpec.FullTree spec.kTreeSpec,
      ∀ w : RWord spec.Col, w.1.length ≤ R →
        (x.1.1 w).1 = (y.1.1 w).1 ∧
        (x.1.1 w).2.1 = (y.1.1 w).2.1 ∧
        (x.1.1 w).2.2.1.1 = (y.1.1 w).2.2.1.1 ∧
        part (x.1.1 w).2.2.1.2 = part (KMark.pt (toSymInt N (y.1.1 w).2.2.1.2)) ∧
        (x.1.1 w).2.2.2 = (y.1.1 w).2.2.2 ∧
        x.1.2.1 w = y.1.2.1 w ∧
        x.1.2.2 w = y.1.2.2 w := by
  -- Extract witnessing cyclic block `(baseOf w, posOf w)` at every present `w` of `y`.
  have hstar_y : ∀ w (hw : (y.1.1 w).1 = true),
      ∃ base : ZMod (2 * N + 1), ∃ pos : spec.Col → Fin d,
        (∀ c₁ c₂, (((spec.cyclicTreeSpec N).bareStarAt y.1.1 w).2 c₁).isRight = true →
          (((spec.cyclicTreeSpec N).bareStarAt y.1.1 w).2 c₂).isRight = true →
          c₁ ≠ c₂ → pos c₁ ≠ pos c₂) ∧
        ∀ c t' vis m, ((spec.cyclicTreeSpec N).bareStarAt y.1.1 w).2 c = Sum.inr (t', (vis, m)) →
          m = base + ((pos c).1 : ZMod (2 * N + 1)) := fun w hw =>
    (y.2.1.2.2.2.2 w hw).2
  let baseOf (w : RWord spec.Col) (hw : (y.1.1 w).1 = true) : ZMod (2 * N + 1) :=
    Classical.choose (hstar_y w hw)
  let posOf (w : RWord spec.Col) (hw : (y.1.1 w).1 = true) : spec.Col → Fin d :=
    Classical.choose (Classical.choose_spec (hstar_y w hw))
  have hpos_inj : ∀ w (hw : (y.1.1 w).1 = true) c₁ c₂,
      (y.1.1 (w.neighbor c₁)).1 = true → (y.1.1 (w.neighbor c₂)).1 = true → c₁ ≠ c₂ →
      posOf w hw c₁ ≠ posOf w hw c₂ := by
    intro w hw c₁ c₂ h1 h2 hne
    have hsp := (Classical.choose_spec (Classical.choose_spec (hstar_y w hw))).1
    apply hsp c₁ c₂ _ _ hne <;> simp [TreeSpec.bareStarAt, h1, h2]
  have hpos_mark : ∀ w (hw : (y.1.1 w).1 = true) c, (y.1.1 (w.neighbor c)).1 = true →
      (y.1.1 (w.edgeWord c)).2.2.1.2 = baseOf w hw + ((posOf w hw c).1 : ZMod (2 * N + 1)) := by
    intro w hw c hc
    have hsp := (Classical.choose_spec (Classical.choose_spec (hstar_y w hw))).2
    exact hsp c (y.1.1 (w.neighbor c)).2.1 (y.1.1 (w.edgeWord c)).2.2.1.1 (y.1.1 (w.edgeWord c)).2.2.1.2
      (by simp only [TreeSpec.bareStarAt, hc, ↓reduceIte])
  let liftZ (w : RWord spec.Col) : ℤ := liftZAux spec N y baseOf posOf w.1.length w rfl
  -- Helper: `liftZ` at length 1.
  have hliftZ_single : ∀ c, (y.1.1 (RWord.single c)).1 = true →
      liftZ (RWord.single c) = toSymInt N (baseOf RWord.nil y.2.1.1) + ((posOf RWord.nil y.2.1.1 c).1 : ℤ) := by
    intro c hc
    have hl : (RWord.single c).1.length = 1 := rfl
    have : liftZ (RWord.single c) = liftZAux spec N y baseOf posOf 1 (RWord.single c) hl := rfl
    rw [this]; unfold liftZAux; rw [dite_eq_left hc]; rfl
  -- Helper: `liftZ` at child `w.neighbor c` of a present `w ≠ nil`.
  have hliftZ_child : ∀ (w : RWord spec.Col) (hw : (y.1.1 w).1 = true) (c cIn : spec.Col),
      w ≠ RWord.nil → w.1.getLast? = some cIn →
      (w.neighbor c).1.length = w.1.length + 1 → (y.1.1 (w.neighbor c)).1 = true →
      liftZ (w.neighbor c) = liftZ w + ((posOf w hw c).1 : ℤ) - ((posOf w hw cIn).1 : ℤ) := by
    intro w hw c cIn hw0 hcIn hgrow hnb_pres
    have hpos_len : 0 < w.1.length := List.length_pos_of_ne_nil (fun h => hw0 (Subtype.ext h))
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos_len)
    have hnb_len : (w.neighbor c).1.length = n + 2 := by omega
    have hnb_par : (w.neighbor c).parent = w := by
      rcases RWord.neighbor_length_cases (w.neighbor c) c with h' | ⟨hpar', _⟩
      · rw [RWord.neighbor_invol] at h'; omega
      · rw [RWord.neighbor_invol] at hpar'; exact hpar'.symm
    have hnb_last : (w.neighbor c).1.getLast? = some c := by
      cases hrev : w.1.reverse with
      | nil => exact (hw0 (Subtype.ext (List.reverse_eq_nil_iff.mp hrev))).elim
      | cons a tail =>
        have hne_ca : c ≠ a := by
          intro h; subst h
          have h1 : (w.neighbor c).1.length = tail.length := by
            simp [RWord.neighbor, RWord.neighborList, hrev, RWord.stepList]
          have h2 : w.1.length = tail.length + 1 := by
            have := congrArg List.length hrev; simp at this; omega
          omega
        simp [RWord.neighbor, RWord.neighborList, hrev, RWord.stepList, hne_ca]
    have hcast_nb : liftZ (w.neighbor c) = liftZAux spec N y baseOf posOf (n + 2) (w.neighbor c) hnb_len := by
      simp only [liftZ]; congr
    have hcast_w : liftZ w = liftZAux spec N y baseOf posOf (n + 1) w hn := by
      simp only [liftZ]; congr
    rw [hcast_nb]
    simp only [liftZAux, hnb_pres, ↓reduceDIte, hnb_last]
    have hsub_par : liftZAux spec N y baseOf posOf (n + 1) (w.neighbor c).parent
        (by rw [RWord.parent_length, hnb_len]; simp) = liftZ w := by
      rw [hcast_w]; congr
    rw [hsub_par]
    have hpos_par : ∀ (h1 : (y.1.1 (w.neighbor c).parent).1 = true) (x : spec.Col),
        posOf (w.neighbor c).parent h1 x = posOf w hw x := by
      intro h1 x; congr
    simp only [hnb_par, hcIn]
  -- Property 1: `liftZ` casts to `(y.1.1 w).2.2.1.2` in `ZMod (2 * N + 1)` for all present `w ≠ nil`.
  have hliftZ_mod : ∀ (n : ℕ) (w : RWord spec.Col), w.1.length = n → (y.1.1 w).1 = true →
      w ≠ RWord.nil → ((liftZ w : ℤ) : ZMod (2 * N + 1)) = (y.1.1 w).2.2.1.2 := by
    intro n
    induction n with
    | zero =>
      intro w hl _ hne
      exact (hne (Subtype.ext (List.eq_nil_of_length_eq_zero hl))).elim
    | succ n ih =>
      intro w hl hw _
      cases n with
      | zero =>
        match hlist : w.1 with
        | [c] =>
          have hw_eq : w = RWord.single c := Subtype.ext hlist
          subst hw_eq
          rw [hliftZ_single c hw]
          push_cast
          rw [cast_toSymInt]
          have hm := hpos_mark RWord.nil y.2.1.1 c (by simpa using hw)
          have hew : (RWord.nil : RWord spec.Col).edgeWord c = RWord.single c := by
            unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
          rw [hew] at hm
          exact hm.symm
        | [] => simp [hlist] at hl
        | _ :: _ :: _ => simp [hlist] at hl
      | succ n =>
        have hw0 : w ≠ RWord.nil := by intro h; rw [h] at hl; simp [RWord.nil] at hl
        have hpar_len : w.parent.1.length = n + 1 := by rw [RWord.parent_length, hl]; simp
        have hpar0 : w.parent ≠ RWord.nil := by intro h; rw [h] at hpar_len; simp [RWord.nil] at hpar_len
        have hpar_pres : (y.1.1 w.parent).1 = true := y.2.1.2.2.1 w hw0 hw
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (fun h => hw0 (Subtype.ext h)))
        obtain ⟨cIn, hcIn⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (fun h => hpar0 (Subtype.ext h)))
        have hw_nb : w.parent.neighbor c = w := (parent_neighbor_of_getLast w c hc).1
        have hgrow : (w.parent.neighbor c).1.length = w.parent.1.length + 1 := by rw [hw_nb]; omega
        have hch := hliftZ_child w.parent hpar_pres c cIn hpar0 hcIn hgrow (by rwa [hw_nb])
        rw [hw_nb] at hch
        rw [hch]
        push_cast
        rw [ih w.parent hpar_len hpar_pres hpar0]
        have hm_c := hpos_mark w.parent hpar_pres c (by rwa [hw_nb])
        have hew_c : w.parent.edgeWord c = w := by
          have hlt_pw : w.parent.1.length < (w.parent.neighbor c).1.length := by omega
          unfold RWord.edgeWord; rw [ite_eq_left hlt_pw, hw_nb]
        rw [hew_c] at hm_c
        have hpar_nb_cIn : w.parent.neighbor cIn = w.parent.parent :=
          (parent_neighbor_of_getLast w.parent cIn hcIn).2
        have hpar_par_pres : (y.1.1 (w.parent.neighbor cIn)).1 = true := by
          rw [hpar_nb_cIn]; exact y.2.1.2.2.1 w.parent hpar0 hpar_pres
        have hm_in := hpos_mark w.parent hpar_pres cIn hpar_par_pres
        have hew_in : w.parent.edgeWord cIn = w.parent := by
          have hpl := RWord.parent_length w.parent
          have hnot : ¬ w.parent.1.length < (w.parent.neighbor cIn).1.length := by
            rw [hpar_nb_cIn]; omega
          unfold RWord.edgeWord; rw [ite_eq_right hnot]
        rw [hew_in] at hm_in
        rw [hm_in, hm_c]
        ring
  -- Property 2: `|liftZ w| ≤ N + w.1.length * (d - 1)` for all `w`.
  have hliftZ_abs : ∀ (n : ℕ) (w : RWord spec.Col), w.1.length = n →
      |liftZ w| ≤ (N : ℤ) + (n : ℤ) * ((d - 1 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      intro w hl
      have : liftZ w = 0 := by
        have hc : liftZ w = spec.liftZAux N y baseOf posOf 0 w hl := by simp only [liftZ]; congr
        rw [hc]; rfl
      rw [this, abs_zero]; positivity
    | succ n ih =>
      intro w hl
      cases n with
      | zero =>
        have hc : liftZ w = liftZAux spec N y baseOf posOf 1 w hl := by simp only [liftZ]; congr
        rw [hc]
        simp only [liftZAux]
        split_ifs with hw
        · match hlist : w.1 with
          | [c] =>
            simp only
            have h1 := toSymInt_abs_le N (baseOf RWord.nil y.2.1.1)
            have h2 : ((posOf RWord.nil y.2.1.1 c).1 : ℤ) ≤ ((d - 1 : ℕ) : ℤ) := by
              have := (posOf RWord.nil y.2.1.1 c).2; omega
            have h3 : (0 : ℤ) ≤ ((posOf RWord.nil y.2.1.1 c).1 : ℤ) := Nat.cast_nonneg _
            have htri := abs_add_le (toSymInt N (baseOf RWord.nil y.2.1.1)) ((posOf RWord.nil y.2.1.1 c).1 : ℤ)
            rw [abs_of_nonneg h3] at htri
            push_cast; linarith
          | [] => simp [hlist] at hl
          | _ :: _ :: _ => simp [hlist] at hl
        · rw [abs_zero]; positivity
      | succ n =>
        have hc : liftZ w = liftZAux spec N y baseOf posOf (n + 2) w hl := by simp only [liftZ]; congr
        rw [hc]
        simp only [liftZAux]
        split_ifs with hw
        · cases h1 : w.1.getLast? with
          | none => rw [abs_zero]; positivity
          | some c =>
            cases h2 : w.parent.1.getLast? with
            | none => rw [abs_zero]; positivity
            | some cIn =>
              have hpar_len : w.parent.1.length = n + 1 := by rw [RWord.parent_length, hl]; simp
              have hpar_ih := ih w.parent hpar_len
              have hpar_eq : liftZAux spec N y baseOf posOf (n + 1) w.parent hpar_len = liftZ w.parent := by
                simp only [liftZ]; congr; exact hpar_len.symm
              rw [hpar_eq]
              have hd_pos : 0 < d := NeZero.pos d
              have hpar_pres : (y.1.1 w.parent).1 = true :=
                y.2.1.2.2.1 w (by intro h; rw [h] at hl; simp [RWord.nil] at hl) hw
              have hpc := (posOf w.parent hpar_pres c).2
              have hpIn := (posOf w.parent hpar_pres cIn).2
              have hdiff : |((posOf w.parent hpar_pres c).1 : ℤ) - ((posOf w.parent hpar_pres cIn).1 : ℤ)| ≤ ((d - 1 : ℕ) : ℤ) := by
                rw [abs_le]; omega
              have hstep : |liftZ w.parent + ((posOf w.parent hpar_pres c).1 : ℤ) - ((posOf w.parent hpar_pres cIn).1 : ℤ)| ≤
                  |liftZ w.parent| + |((posOf w.parent hpar_pres c).1 : ℤ) - ((posOf w.parent hpar_pres cIn).1 : ℤ)| := by
                rw [add_sub_assoc]
                exact abs_add_le _ _
              push_cast at hpar_ih ⊢
              nlinarith
        · rw [abs_zero]; positivity
  -- Build the lifted `KMark d` star at every present `w` of `y`.
  let liftedStar (w : RWord spec.Col) : spec.kTreeSpec.StarData :=
    ((y.1.1 w).2.1, fun c =>
      if (y.1.1 (w.neighbor c)).1 = true then
        Sum.inr ((y.1.1 (w.neighbor c)).2.1,
          ((y.1.1 (w.edgeWord c)).2.2.1.1, KMark.pt (liftZ (w.edgeWord c))))
      else Sum.inl ())
  have hliftedStar_mem : ∀ w, (y.1.1 w).1 = true → liftedStar w ∈ spec.kTreeSpec.allowedStar := by
    intro w hw
    have hproj : spec.projStar (liftedStar w) = spec.projStar ((spec.cyclicTreeSpec N).bareStarAt y.1.1 w) := by
      refine Prod.ext rfl (funext fun c => ?_)
      by_cases hc : (y.1.1 (w.neighbor c)).1 = true <;> simp [projStar, liftedStar, TreeSpec.bareStarAt, hc]
    refine ⟨hproj.symm ▸ (y.2.1.2.2.2.2 w hw).1, ?_⟩
    by_cases hw0 : w = RWord.nil
    · subst hw0
      refine ⟨KMark.pt (toSymInt N (baseOf RWord.nil y.2.1.1)), posOf RWord.nil y.2.1.1, ?_, ?_⟩
      · intro c₁ c₂ h1 h2 hne
        simp only [liftedStar, RWord.neighbor_nil] at h1 h2
        have h1' : (y.1.1 (RWord.nil.neighbor c₁)).1 = true := by
          rw [RWord.neighbor_nil]; by_contra hf; simp [hf] at h1
        have h2' : (y.1.1 (RWord.nil.neighbor c₂)).1 = true := by
          rw [RWord.neighbor_nil]; by_contra hf; simp [hf] at h2
        exact hpos_inj RWord.nil y.2.1.1 c₁ c₂ h1' h2' hne
      · intro c t' vis m hm
        simp only [liftedStar, RWord.neighbor_nil] at hm
        by_cases hc : (y.1.1 (RWord.single c)).1 = true
        · simp only [hc, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hm
          rw [← hm.2.2, KMark.shift_iterate_pt]
          have hew : (RWord.nil : RWord spec.Col).edgeWord c = RWord.single c := by
            unfold RWord.edgeWord; rw [RWord.neighbor_nil]; simp [RWord.nil, RWord.single]
          rw [hew, hliftZ_single c hc]
        · simp [hc] at hm
    · obtain ⟨cIn, hcIn⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (fun h => hw0 (Subtype.ext h)))
      let baseZ : ℤ := liftZ w - ((posOf w hw cIn).1 : ℤ)
      refine ⟨KMark.pt baseZ, posOf w hw, ?_, ?_⟩
      · intro c₁ c₂ h1 h2 hne
        simp only [liftedStar] at h1 h2
        have h1' : (y.1.1 (w.neighbor c₁)).1 = true := by by_contra hf; simp [hf] at h1
        have h2' : (y.1.1 (w.neighbor c₂)).1 = true := by by_contra hf; simp [hf] at h2
        exact hpos_inj w hw c₁ c₂ h1' h2' hne
      · intro c t' vis m hm
        simp only [liftedStar] at hm
        by_cases hc : (y.1.1 (w.neighbor c)).1 = true
        · simp only [hc, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at hm
          rw [← hm.2.2, KMark.shift_iterate_pt]
          congr 1
          rcases RWord.neighbor_length_cases w c with hgrow | ⟨hpar_eq, hshrink⟩
          · have hew : w.edgeWord c = w.neighbor c := by
              simp [RWord.edgeWord, show w.1.length < (w.neighbor c).1.length by omega]
            rw [hew, hliftZ_child w hw c cIn hw0 hcIn hgrow hc]
            simp only [baseZ]; ring
          · have hce : c = cIn := by
              have hlast := List.getLast?_eq_some_getLast (fun h => hw0 (Subtype.ext h))
              rw [hcIn] at hlast
              have hweq := List.dropLast_append_getLast (fun h => hw0 (Subtype.ext h))
              rw [← Option.some.inj hlast] at hweq
              have hrev : w.1.reverse = cIn :: w.1.dropLast.reverse := by
                conv_lhs => rw [← hweq]; simp
              by_contra hne
              have hlen : (w.neighbor c).1.length = w.1.dropLast.length + 2 := by
                simp [RWord.neighbor, RWord.neighborList, hrev, RWord.stepList, hne]
              have hlenw : w.1.length = w.1.dropLast.length + 1 := by
                conv_lhs => rw [← hweq]
                rw [List.length_append, List.length_singleton]
              omega
            subst hce
            have hew : w.edgeWord c = w := by
              have hnot : ¬ w.1.length < (w.neighbor c).1.length := by omega
              unfold RWord.edgeWord; rw [ite_eq_right hnot]
            rw [hew]
            simp only [baseZ]; ring
        · simp [hc] at hm
  -- Direct global tree lift (§3.3): replace only the `K`-mark by `KMark.pt (liftZ w)` everywhere,
  -- leaving presence, vertex types, visible data, free bits, and distance markings unchanged.
  let xBareRaw : spec.kTreeSpec.BareRaw := fun w =>
    ((y.1.1 w).1, (y.1.1 w).2.1, ((y.1.1 w).2.2.1.1, KMark.pt (liftZ w)), (y.1.1 w).2.2.2)
  have hliftZ_false : ∀ w : RWord spec.Col, (y.1.1 w).1 = false → liftZ w = 0 := by
    intro w hw
    cases hlen : w.1.length with
    | zero =>
      have : w = RWord.nil := Subtype.ext (List.eq_nil_of_length_eq_zero hlen)
      subst this; rw [y.2.1.1] at hw; cases hw
    | succ n =>
      cases n with
      | zero => simp [liftZ, hlen, liftZAux, hw]
      | succ m => simp [liftZ, hlen, liftZAux, hw]
  have hxBareValid : spec.kTreeSpec.IsBareValid xBareRaw := by
    refine ⟨y.2.1.1, ?_, y.2.1.2.2.1, ?_, ?_⟩
    · have h0 : (y.1.1 RWord.nil).2.2.1.1 = default := congrArg Prod.fst y.2.1.2.1
      exact Prod.ext h0 rfl
    · intro w hw
      have hdy := y.2.1.2.2.2.1 w hw
      have h1 : (y.1.1 w).2.2.1.1 = default := congrArg Prod.fst hdy.2.1
      refine ⟨hdy.1, Prod.ext h1 ?_, hdy.2.2⟩
      dsimp only [xBareRaw]; rw [hliftZ_false w hw]; rfl
    · intro w hw
      have hstar : spec.kTreeSpec.bareStarAt xBareRaw w = liftedStar w := by
        refine Prod.ext rfl (funext fun c => ?_)
        simp only [TreeSpec.bareStarAt, liftedStar, xBareRaw]
      rw [hstar]
      exact hliftedStar_mem w hw
  let x : TreeSpec.FullTree spec.kTreeSpec :=
    ⟨(xBareRaw, y.1.2.1, y.1.2.2), hxBareValid, y.2.2.1, y.2.2.2.1, y.2.2.2.2⟩
  refine ⟨x, fun w hwle => ?_⟩
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  change part (KMark.pt (liftZ w)) = part (KMark.pt (toSymInt N (y.1.1 w).2.2.1.2))
  by_cases hyw : (y.1.1 w).1 = true
  · by_cases hw0 : w = RWord.nil
    · subst hw0
      have h0 : liftZ RWord.nil = 0 := rfl
      have hy0 : (y.1.1 RWord.nil).2.2.1.2 = 0 := congrArg Prod.snd y.2.1.2.1
      rw [h0, hy0, toSymInt_zero]
    · have hmod := hliftZ_mod w.1.length w rfl hyw hw0
      have habs := hliftZ_abs w.1.length w rfl
      have hleD : |liftZ w| ≤ (N : ℤ) + (((R + 1) * (d - 1) : ℕ) : ℤ) := by
        have : (w.1.length : ℤ) * ((d - 1 : ℕ) : ℤ) ≤ ((R + 1 : ℕ) : ℤ) * ((d - 1 : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)
        push_cast at this ⊢; linarith
      have hleD' : -(N : ℤ) - (((R + 1) * (d - 1) : ℕ) : ℤ) ≤ liftZ w ∧
          liftZ w ≤ (N : ℤ) + (((R + 1) * (d - 1) : ℕ) : ℤ) := by
        have := abs_le.mp hleD; constructor <;> linarith
      have hagree := toSymInt_tail_agree (d := d) hdvd hN (z := liftZ w) hleD'
      rw [hmod] at hagree
      rcases hagree with heq | ⟨hb1, hb2, htl⟩
      · rw [heq]
      · rw [htail _ hb1, htail _ hb2, htl]
  · have hyf : (y.1.1 w).1 = false := Bool.eq_false_iff.mpr hyw
    have hdy := y.2.1.2.2.2.1 w hyf
    have h2 : (y.1.1 w).2.2.1.2 = 0 := congrArg Prod.snd hdy.2.1
    rw [hliftZ_false w hyf, h2, toSymInt_zero]

end BlockTreeSpec
end Paper3
