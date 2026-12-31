import Paper6.MarkClosed
import Paper6.MarkStep
import Paper6.MarkLabels

/-! # Putting the finite marking stages together, end of §6.3 -/

noncomputable section
namespace Paper6
open Classical Set Topology Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B W : Type} [Group Γ] [MulAction Γ B] [MulAction Γ W]
  [TopologicalSpace B] [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B]
  [ContinuousConstSMul Γ B] {S : Finset Γ} {D : Proper S}
  {J : ℕ → Shape Γ} {E : ℕ → Set B} {A : ℕ → Set W}
  {R : Readings Γ B W} {n Δ : ℕ}

/-- At a finite stage, completing the prescribed data is enough to
produce a point above every base point. This does not require that the
flow completion itself be continuous. -/
theorem markLocus_points (hf : Paper1.IsFreeAction Γ B) (data : MarkData D J E Δ n)
    {L : Type} [TopologicalSpace L] (zero : L) {P : ℕ → ℕ → Γ → L}
    (hp : Labels.Consistent J P n)
    (complete : ∀ (b : B) (M : ℕ → Set Γ) (c : ℕ → Γ → L),
      (∀ i < n, M i ⊆ sites Γ E b i) → Nested J M n → Separated D J M n →
      Covers D J M (sites Γ E b) n → (∀ i, n ≤ i → M i = ∅) →
      (∀ i < n, ∀ g ∈ M i, ∀ k ≤ i, ∀ v ∈ (J i).B, c k (g*v) = P i k v) →
      (∀ k v, v ∉ protectedAt J M k n → c k v = zero) →
      ∃ y, R.base y = b ∧ R.mark y = M ∧ ∀ i < n, ∀ g ∈ M i, g⁻¹ • y ∈ A i)
    (b : B) : ∃ y ∈ markLocus D J E R A n, R.base y = b := by
  obtain ⟨F,c,h,_,_,empty,_,_,cp,cf⟩ := Labels.choose hf data.geo data.lists data.clopen zero hp
  obtain ⟨adm,hn,hs,hc⟩ := h b
  obtain ⟨y,hb,hm,ha⟩ :=
    complete b (F b) (c b) adm hn hs hc (empty b) (cp b) (cf b)
  refine ⟨y,?_,hb⟩
  change (∀ i < n, ∀ g ∈ R.mark y i, g ∈ sites Γ E (R.base y) i ∧ g⁻¹ • y ∈ A i) ∧
    Nested J (R.mark y) n ∧ Separated D J (R.mark y) n ∧
    Covers D J (R.mark y) (sites Γ E (R.base y)) n
  rw [hb,hm]
  exact ⟨fun i hi g hg => ⟨adm i hi hg,ha i hi g hg⟩,hn,hs,hc⟩

variable [TopologicalSpace W] [CompactSpace W] [ContinuousConstSMul Γ W]

omit [CompactSpace B] [T2Space B] in
/-- Given the scheduled witnesses and their copied patterns, the
intersection is compact, nonempty and minimal. The returned stage
data also give the protection tests on the marked factor (§7.4). -/
theorem mark_limit [MulAction.IsMinimal Γ B]
    (eb : ∀ (g : Γ) y, R.base (g • y) = g • R.base y)
    (em : ∀ (g : Γ) y i v, v ∈ R.mark (g • y) i ↔ g⁻¹*v ∈ R.mark y i)
    (cm : ∀ i v, IsClopen {w | v ∈ R.mark w i}) (obs : IsInducing R.record)
    (data : ∀ n, MarkData D J E Δ n) (ca : ∀ i, IsClosed (A i))
    {t : ℕ → Test Γ B} (rep : Test.Repeats t)
    (witness : ∀ n, let U := Test.chosen R (t n) n (markLocus D J E R A n)
                    ∃ w ∈ markLocus D J E R A n, Witness R J U n w ∧
                      ∀ y ∈ A n, AtCenter R J U n w y) :
    ∃ (Y : ℕ → SubMulAction Γ W) (X : SubMulAction Γ W),
      (∀ n, (Y n : Set W) = markLocus D J E R A n) ∧
      (∀ n, IsClosed (Y n : Set W)) ∧ (∀ n, (Y (n+1) : Set W) ⊆ Y n) ∧
      MarkStages D J E R Y t ∧ (X : Set W) = ⋂ n, (Y n : Set W) ∧
      IsClosed (X : Set W) ∧ (X : Set W).Nonempty ∧ MulAction.IsMinimal Γ X := by
  let Y : ℕ → SubMulAction Γ W := fun n =>
    { carrier := markLocus D J E R A n
      smul_mem' := fun g _ h => markLocus_shift eb em g h }
  let X : SubMulAction Γ W :=
    { carrier := ⋂ n, (Y n : Set W)
      smul_mem' := fun g _ h => mem_iInter.mpr fun n => (Y n).smul_mem g (mem_iInter.mp h n) }
  have cl (n : ℕ) : IsClosed (Y n : Set W) :=
    markLocus_closed obs.continuous.fst cm (data n).clopen (fun i _ => ca i)
  have dec (n : ℕ) : (Y (n+1) : Set W) ⊆ Y n := markLocus_mono (Nat.le_succ _)
  have ne (n : ℕ) : (Y n : Set W).Nonempty := by
    obtain ⟨w,hw,_⟩ := witness n
    exact ⟨w,hw⟩
  have s : MarkStages D J E R Y t := by
    refine ⟨rep,fun g y i => by simpa using em g⁻¹ y i 1,fun n => (data (n+1)).geo,
      fun n => (data (n+1)).ball n (Nat.lt_succ_self _),
      fun n => ((data (n+1)).clopen n (Nat.lt_succ_self _)).isOpen,
      fun n => (data (n+1)).ne n (Nat.lt_succ_self _),
      fun _ _ h => h.2.1,fun _ _ h => h.2.2.1,fun _ _ h => h.2.2.2,?_⟩
    intro n
    obtain ⟨w,hw,hw',pat⟩ := witness n
    refine ⟨w,hw,hw',fun y hy h => pat y ?_⟩
    simpa using (hy.1 n (Nat.lt_succ_self _) _ h).2
  exact ⟨Y,X,fun _ => rfl,cl,dec,s,rfl,isClosed_iInter cl,
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (Y n : Set W)) dec ne (cl 0).isCompact cl,
    s.minimal (X := X) rfl obs⟩

end Paper6
