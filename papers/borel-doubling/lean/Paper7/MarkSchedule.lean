import Paper7.MarkScheduleBase

/-! # Paper 7, §14.4. The partition theorem on the full shift

Change coordinates between the reduced-word boards and the given group
isomorphism. Reading a bit of the factor name on any translated board
recovers it on the identity board, so the orbit map is injective.
-/

noncomputable section
open Monoid Monoid.CoprodI Function Set Classical
open Paper2.EdgeGame Paper7.Layer

namespace Paper7.MarksGame

variable {G I H : Type} [Group G] [Group H]

private def index (e : CoprodI (fun _ : I => H) ≃* G) : G ≃ Words I H :=
  e.symm.toEquiv.trans Word.equiv

private theorem index_shift (e : CoprodI (fun _ : I => H) ≃* G)
    (i : I) (a : H) (g : G) :
    index e ((e (includeFactor i a))⁻¹ * g) = includeFactor i a⁻¹ • index e g := by
  change e.symm ((e (includeFactor i a))⁻¹ * g) • (Word.empty : Words I H) =
    includeFactor i a⁻¹ • (e.symm g • (Word.empty : Words I H))
  rw [map_mul,map_inv,MulEquiv.symm_apply_apply,map_inv,mul_smul]

variable [Countable I] [Nonempty I]

/-- Package the component bits of each reduced word in a single
Cantor-valued coordinate. -/
private def recode (e : CoprodI (fun _ : I => H) ≃* G)
    (t : Bit I H → Bool) (g : G) : Cantor :=
  encode (fun p : I × ℕ => t (index e g,p))

private theorem recode_continuous (e : CoprodI (fun _ : I => H) ≃* G) :
    Continuous (recode e) :=
  continuous_pi fun g => continuous_encode.comp
    (continuous_pi fun p => continuous_apply (index e g,p))

private theorem recode_measurable (e : CoprodI (fun _ : I => H) ≃* G) :
    Measurable (recode e) := by
  apply Measurable.of_eval
  intro g
  exact continuous_encode.measurable.comp
    (Measurable.of_eval fun p => measurable_pi_apply (index e g,p))

private theorem recode_injective (e : CoprodI (fun _ : I => H) ≃* G) :
    Injective (recode e) := by
  intro t u h
  funext ⟨w,p⟩
  obtain ⟨g,rfl⟩ := (index e).surjective w
  exact congrFun (encode_injective (congrFun h g)) p

variable [Countable H]

omit [Nonempty I] in
private theorem play_injective (i : I) (τ : Second ℕ) :
    Injective (fun x : H → Cantor => (board i H).play τ x 1) := by
  intro x y h
  funext a k
  have bit (z : H → Cantor) :
      z a k = (board i H).play τ z 1 (includeFactor i a • (Word.empty : Words I H),i,k) := by
    rw [← (board i H).key_bit τ z a k]
    exact (board i H).translate τ z a (board_translate i a Word.empty (i,k))
  exact (bit x).trans ((congrFun h _).trans (bit y).symm)

private theorem play_equivariant (e : CoprodI (fun _ : I => H) ≃* G)
    (i : I) (τ : Second ℕ) (a : H) (x : H → Cantor) :
    recode e ((board i H).play τ (shift a x) 1) =
      shift (e (includeFactor i a)) (recode e ((board i H).play τ x 1)) := by
  change recode e ((board i H).play τ (move a x) 1) = _
  rw [Board.play_move,mul_one]
  funext g
  unfold shift recode
  rw [index_shift]
  apply congrArg encode
  funext p
  exact (board i H).translate τ x a⁻¹ (board_translate i a⁻¹ (index e g) p)

/-- Full-shift partition theorem for a countable free product of
countable copies of a group, transported along any isomorphism. -/
theorem full_shift (e : CoprodI (fun _ : I => H) ≃* G)
    (p : (G → Cantor) → I) (hp : ∀ i, MeasurableSet {z | p z = i}) :
    ∃ i : I, ∃ F : (H → Cantor) → G → Cantor, Continuous F ∧ Injective F ∧
      (∀ a z, F (shift a z) =
        shift (e (CoprodI.of (M := fun _ : I => H) (i := i) a)) (F z)) ∧
      ∀ z, p (F z) = i := by
  obtain ⟨i,τ,win⟩ := (schedule I H).force (p ∘ recode e)
    (fun i => (hp i).preimage (recode_measurable e))
  exact ⟨i,fun z => recode e ((board i H).play τ z 1),
    (recode_continuous e).comp ((board i H).continuous_play τ 1),
    (recode_injective e).comp (play_injective i τ),play_equivariant e i τ,
    fun _ => win _⟩

end Paper7.MarksGame
