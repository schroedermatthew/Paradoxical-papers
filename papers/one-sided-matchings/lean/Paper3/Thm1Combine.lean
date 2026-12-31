import Paper3.Thm1RouteSums

/-!
# Paper 3, §8.1: Combined one-sided covering load (`combine_coversLoad`)
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace Theorem1

open TreeSpec BlockTreeSpec PartialForests Charges BaireCompletion Assembly TableAlgebra

section SpectraVerification

variable {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
variable {aT0 aT1 aU0 aU1 g : Fin d → ℕ}
variable (AF : AssembledForest hd hm aT0 aT1 aU0 aU1 g)

/-- Helper: combine four old-space loads covering side `s` with `auxLoad0`/`auxLoad1` to obtain a
`CoversLoad s k` on `AF.G` (§8.1)! -/
theorem combine_coversLoad (s : Bool) (k : ℕ)
    {ℓT0 : SpT0 hd hm aT0 aT1 g → Fin (d + 1) → ℕ}
    {ℓT1 : SpT1 hd hm aT0 aT1 g → Fin (d + 1) → ℕ}
    {ℓU0 : SpU0 hd hm aU0 aU1 g → Fin (d + 1) → ℕ}
    {ℓU1 : SpU1 hd hm aU0 aU1 g → Fin (d + 1) → ℕ}
    (hT0v : (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec.toColorGraph.ValidLoad ℓT0)
    (hT1v : (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec.toColorGraph.ValidLoad ℓT1)
    (hU0v : (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec.toColorGraph.ValidLoad ℓU0)
    (hU1v : (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec.toColorGraph.ValidLoad ℓU1)
    (hT0_nt : ∀ x, levelSide false (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 < 2 * m →
      ∑ c : Fin (d + 1), ℓT0 x c = k)
    (hT0_tm : ∀ x, levelSide false (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m →
      ∀ c, ℓT0 x c = 0)
    (hT0_le : ∀ x, ∑ c : Fin (d + 1), ℓT0 x c ≤ k)
    (hT1_nt : ∀ x, levelSide true (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 < 2 * m →
      ∑ c : Fin (d + 1), ℓT1 x c = k)
    (hT1_tm : ∀ x, levelSide true (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m →
      ∀ c, ℓT1 x c = 0)
    (hT1_le : ∀ x, ∑ c : Fin (d + 1), ℓT1 x c ≤ k)
    (hU0_nt : ∀ x, levelSide false (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 < 2 * m →
      ∑ c : Fin (d + 1), ℓU0 x c = k)
    (hU0_tm : ∀ x, levelSide false (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m →
      ∀ c, ℓU0 x c = 0)
    (hU0_le : ∀ x, ∑ c : Fin (d + 1), ℓU0 x c ≤ k)
    (hU1_nt : ∀ x, levelSide true (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 < 2 * m →
      ∑ c : Fin (d + 1), ℓU1 x c = k)
    (hU1_tm : ∀ x, levelSide true (x.1.1 RWord.nil).2.1 = s → (x.1.1 RWord.nil).2.1.1 = 2 * m →
      ∀ c, ℓU1 x c = 0)
    (hU1_le : ∀ x, ∑ c : Fin (d + 1), ℓU1 x c ≤ k) :
    AF.G.CoversLoad s k
      (fun x c => combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1 x c +
        (if s = false then auxLoad0 hd hm AF k x c else auxLoad1 hd hm AF k x c)) := by
  have hcomb_eval : ∀ x,
      (∑ c : Fin (d + 1), combineOldLoads hd hm AF ℓT0 ℓT1 ℓU0 ℓU1 x c) =
      match x with
      | Sum.inl (Sum.inl (Sum.inl xT0)) => ∑ c, ℓT0 xT0 c
      | Sum.inl (Sum.inl (Sum.inr xT1)) => ∑ c, ℓT1 xT1 c
      | Sum.inl (Sum.inr (Sum.inl xU0)) => ∑ c, ℓU0 xU0 c
      | Sum.inl (Sum.inr (Sum.inr xU1)) => ∑ c, ℓU1 xU1 c
      | Sum.inr _ => 0 := fun x => by
    simp only [combineOldLoads, Finset.sum_add_distrib]
    rcases x with ((xT0 | xT1) | (xU0 | xU1)) | aux
    · have h0 : ∀ c, embedOldLoad (embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT0
          ((embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT0) c = ℓT0 xT0 c :=
        embedOldLoad_apply_mem _ _ xT0
      have h1 : ∀ c, embedOldLoad (embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT1
          ((embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT0) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h2 : ∀ c, embedOldLoad (embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓU0
          ((embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT0) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h3 : ∀ c, embedOldLoad (embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓU1
          ((embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT0) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      change ∑ c, embedOldLoad (embT0 ..) ℓT0 ((embT0 ..).toFun xT0) c +
        ∑ c, embedOldLoad (embT1 ..) ℓT1 ((embT0 ..).toFun xT0) c +
        ∑ c, embedOldLoad (embU0 ..) ℓU0 ((embT0 ..).toFun xT0) c +
        ∑ c, embedOldLoad (embU1 ..) ℓU1 ((embT0 ..).toFun xT0) c = _
      simp [h0, h1, h2, h3]
    · have h0 : ∀ c, embedOldLoad (embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT0
          ((embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT1) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h1 : ∀ c, embedOldLoad (embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT1
          ((embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT1) c = ℓT1 xT1 c :=
        embedOldLoad_apply_mem _ _ xT1
      have h2 : ∀ c, embedOldLoad (embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓU0
          ((embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT1) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h3 : ∀ c, embedOldLoad (embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓU1
          ((embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xT1) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      change ∑ c, embedOldLoad (embT0 ..) ℓT0 ((embT1 ..).toFun xT1) c +
        ∑ c, embedOldLoad (embT1 ..) ℓT1 ((embT1 ..).toFun xT1) c +
        ∑ c, embedOldLoad (embU0 ..) ℓU0 ((embT1 ..).toFun xT1) c +
        ∑ c, embedOldLoad (embU1 ..) ℓU1 ((embT1 ..).toFun xT1) c = _
      simp [h0, h1, h2, h3]
    · have h0 : ∀ c, embedOldLoad (embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT0
          ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU0) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h1 : ∀ c, embedOldLoad (embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT1
          ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU0) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h2 : ∀ c, embedOldLoad (embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓU0
          ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU0) c = ℓU0 xU0 c :=
        embedOldLoad_apply_mem _ _ xU0
      have h3 : ∀ c, embedOldLoad (embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓU1
          ((embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU0) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      change ∑ c, embedOldLoad (embT0 ..) ℓT0 ((embU0 ..).toFun xU0) c +
        ∑ c, embedOldLoad (embT1 ..) ℓT1 ((embU0 ..).toFun xU0) c +
        ∑ c, embedOldLoad (embU0 ..) ℓU0 ((embU0 ..).toFun xU0) c +
        ∑ c, embedOldLoad (embU1 ..) ℓU1 ((embU0 ..).toFun xU0) c = _
      simp [h0, h1, h2, h3]
    · have h0 : ∀ c, embedOldLoad (embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT0
          ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU1) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h1 : ∀ c, embedOldLoad (embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT1
          ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU1) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h2 : ∀ c, embedOldLoad (embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓU0
          ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU1) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h3 : ∀ c, embedOldLoad (embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓU1
          ((embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)).toFun xU1) c = ℓU1 xU1 c :=
        embedOldLoad_apply_mem _ _ xU1
      change ∑ c, embedOldLoad (embT0 ..) ℓT0 ((embU1 ..).toFun xU1) c +
        ∑ c, embedOldLoad (embT1 ..) ℓT1 ((embU1 ..).toFun xU1) c +
        ∑ c, embedOldLoad (embU0 ..) ℓU0 ((embU1 ..).toFun xU1) c +
        ∑ c, embedOldLoad (embU1 ..) ℓU1 ((embU1 ..).toFun xU1) c = _
      simp [h0, h1, h2, h3]
    · have h0 : ∀ c, embedOldLoad (embT0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT0 (Sum.inr aux) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h1 : ∀ c, embedOldLoad (embT1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓT1 (Sum.inr aux) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h2 : ∀ c, embedOldLoad (embU0 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓU0 (Sum.inr aux) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      have h3 : ∀ c, embedOldLoad (embU1 hd hm aT0 aT1 aU0 aU1 g (P := AF.P)) ℓU1 (Sum.inr aux) c = 0 :=
        embedOldLoad_apply_notMem _ _ (fun _ h => by cases h)
      simp [h0, h1, h2, h3]
  have haux0_eval : ∀ x, (∑ c : Fin (d + 1), auxLoad0 hd hm AF k x c) =
      match x with
      | Sum.inl (Sum.inl (Sum.inl xT0)) => if xT0 ∈ termSetT hd hm aT0 aT1 g false then k else 0
      | Sum.inl (Sum.inr (Sum.inl xU0)) => if xU0 ∈ termSetU hd hm aU0 aU1 g false then k else 0
      | Sum.inl _ => 0
      | Sum.inr _ => k := fun x => by
    simp only [auxLoad0, Finset.sum_add_distrib, sum_term0Load_eval, sum_qIdLoad_eval]
    rw [sum_alpha_eval hd hm AF (fun _ _ => k) x]
    rcases x with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1)) <;> simp
  have haux1_eval : ∀ x, (∑ c : Fin (d + 1), auxLoad1 hd hm AF k x c) =
      match x with
      | Sum.inl (Sum.inl (Sum.inr xT1)) => if xT1 ∈ termSetT hd hm aT0 aT1 g true then k else 0
      | Sum.inl (Sum.inr (Sum.inr xU1)) => if xU1 ∈ termSetU hd hm aU0 aU1 g true then k else 0
      | Sum.inl _ => 0
      | Sum.inr _ => k := fun x => by
    simp only [auxLoad1, Finset.sum_add_distrib, sum_term1Load_eval, sum_betaLoad_eval, sum_gammaLoad_eval]
    rcases x with ((xT0 | xT1) | (xU0 | xU1)) | (((tR1 | tR0) | (tJ0 | tJ1)) | (q0 | q1)) <;> simp
  refine ⟨validLoad_add (combineOldLoads_valid hd hm AF hT0v hT1v hU0v hU1v)
      (by cases s; exact auxLoad0_valid hd hm AF k; exact auxLoad1_valid hd hm AF k), ?_, ?_⟩
  · intro x hx
    rw [side_eq] at hx
    rw [Finset.sum_add_distrib, hcomb_eval x]
    cases s with
    | false =>
      simp only [↓reduceIte, haux0_eval x]
      rcases x with ((xT0 | xT1) | (xU0 | xU1)) | aux
      · by_cases htm : (xT0.1.1 RWord.nil).2.1.1 = 2 * m
        · have h0 : ∑ c, ℓT0 xT0 c = 0 := Finset.sum_eq_zero fun c _ => hT0_tm xT0 hx htm c
          have hm' : xT0 ∈ termSetT hd hm aT0 aT1 g false := htm
          simp [h0, hm']
        · have hnt : (xT0.1.1 RWord.nil).2.1.1 < 2 * m := by have := (xT0.1.1 RWord.nil).2.1.2; omega
          have hm' : xT0 ∉ termSetT hd hm aT0 aT1 g false := htm
          simp [hT0_nt xT0 hx hnt, hm']
      · have hnt : (xT1.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xT1.1.1 RWord.nil).2.1.2
          have hne : (xT1.1.1 RWord.nil).2.1.1 ≠ 2 * m := fun h => by
            change levelSide true (xT1.1.1 RWord.nil).2.1 = false at hx; simp [levelSide, h] at hx
          omega
        simp [hT1_nt xT1 hx hnt]
      · by_cases htm : (xU0.1.1 RWord.nil).2.1.1 = 2 * m
        · have h0 : ∑ c, ℓU0 xU0 c = 0 := Finset.sum_eq_zero fun c _ => hU0_tm xU0 hx htm c
          have hm' : xU0 ∈ termSetU hd hm aU0 aU1 g false := htm
          simp [h0, hm']
        · have hnt : (xU0.1.1 RWord.nil).2.1.1 < 2 * m := by have := (xU0.1.1 RWord.nil).2.1.2; omega
          have hm' : xU0 ∉ termSetU hd hm aU0 aU1 g false := htm
          simp [hU0_nt xU0 hx hnt, hm']
      · have hnt : (xU1.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xU1.1.1 RWord.nil).2.1.2
          have hne : (xU1.1.1 RWord.nil).2.1.1 ≠ 2 * m := fun h => by
            change levelSide true (xU1.1.1 RWord.nil).2.1 = false at hx; simp [levelSide, h] at hx
          omega
        simp [hU1_nt xU1 hx hnt]
      · simp
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte, haux1_eval x]
      rcases x with ((xT0 | xT1) | (xU0 | xU1)) | aux
      · have hnt : (xT0.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xT0.1.1 RWord.nil).2.1.2
          have hne : (xT0.1.1 RWord.nil).2.1.1 ≠ 2 * m := fun h => by
            change levelSide false (xT0.1.1 RWord.nil).2.1 = true at hx; simp [levelSide, h] at hx
          omega
        simp [hT0_nt xT0 hx hnt]
      · by_cases htm : (xT1.1.1 RWord.nil).2.1.1 = 2 * m
        · have h0 : ∑ c, ℓT1 xT1 c = 0 := Finset.sum_eq_zero fun c _ => hT1_tm xT1 hx htm c
          have hm' : xT1 ∈ termSetT hd hm aT0 aT1 g true := htm
          simp [h0, hm']
        · have hnt : (xT1.1.1 RWord.nil).2.1.1 < 2 * m := by have := (xT1.1.1 RWord.nil).2.1.2; omega
          have hm' : xT1 ∉ termSetT hd hm aT0 aT1 g true := htm
          simp [hT1_nt xT1 hx hnt, hm']
      · have hnt : (xU0.1.1 RWord.nil).2.1.1 < 2 * m := by
          have := (xU0.1.1 RWord.nil).2.1.2
          have hne : (xU0.1.1 RWord.nil).2.1.1 ≠ 2 * m := fun h => by
            change levelSide false (xU0.1.1 RWord.nil).2.1 = true at hx; simp [levelSide, h] at hx
          omega
        simp [hU0_nt xU0 hx hnt]
      · by_cases htm : (xU1.1.1 RWord.nil).2.1.1 = 2 * m
        · have h0 : ∑ c, ℓU1 xU1 c = 0 := Finset.sum_eq_zero fun c _ => hU1_tm xU1 hx htm c
          have hm' : xU1 ∈ termSetU hd hm aU0 aU1 g true := htm
          simp [h0, hm']
        · have hnt : (xU1.1.1 RWord.nil).2.1.1 < 2 * m := by have := (xU1.1.1 RWord.nil).2.1.2; omega
          have hm' : xU1 ∉ termSetU hd hm aU0 aU1 g true := htm
          simp [hU1_nt xU1 hx hnt, hm']
      · simp
  · intro x hx
    rw [side_eq] at hx
    rw [Finset.sum_add_distrib, hcomb_eval x]
    cases s with
    | false =>
      simp only [↓reduceIte, haux0_eval x]
      rcases x with ((xT0 | xT1) | (xU0 | xU1)) | aux
      · have hnot : xT0 ∉ termSetT hd hm aT0 aT1 g false := fun h => by
          change levelSide false (xT0.1.1 RWord.nil).2.1 = true at hx
          have : (xT0.1.1 RWord.nil).2.1.1 = 2 * m := h; simp [levelSide, this] at hx
        simpa [hnot] using hT0_le xT0
      · simpa using hT1_le xT1
      · have hnot : xU0 ∉ termSetU hd hm aU0 aU1 g false := fun h => by
          change levelSide false (xU0.1.1 RWord.nil).2.1 = true at hx
          have : (xU0.1.1 RWord.nil).2.1.1 = 2 * m := h; simp [levelSide, this] at hx
        simpa [hnot] using hU0_le xU0
      · simpa using hU1_le xU1
      · simp
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte, haux1_eval x]
      rcases x with ((xT0 | xT1) | (xU0 | xU1)) | aux
      · simpa using hT0_le xT0
      · have hnot : xT1 ∉ termSetT hd hm aT0 aT1 g true := fun h => by
          change levelSide true (xT1.1.1 RWord.nil).2.1 = false at hx
          have : (xT1.1.1 RWord.nil).2.1.1 = 2 * m := h; simp [levelSide, this] at hx
        simpa [hnot] using hT1_le xT1
      · simpa using hU0_le xU0
      · have hnot : xU1 ∉ termSetU hd hm aU0 aU1 g true := fun h => by
          change levelSide true (xU1.1.1 RWord.nil).2.1 = false at hx
          have : (xU1.1.1 RWord.nil).2.1.1 = 2 * m := h; simp [levelSide, this] at hx
        simpa [hnot] using hU1_le xU1
      · simp


end SpectraVerification
end Theorem1
end Paper3
