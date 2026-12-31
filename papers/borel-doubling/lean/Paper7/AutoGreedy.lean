import Paper7.AutoPorts

/-!
# Paper 7, §9.1. A finite proper coloring of the parent forest

The increasing natural rank already supplies countably many independent
classes. Greedily avoid colors of children, which have smaller rank. This
uses at most the number of move labels plus one colors. Finite-depth
approximations stabilize even when the parent labels are themselves
given by approximations that stabilize pointwise.
-/

noncomputable section
open Classical Filter

namespace Paper7.Auto
open Pairing

variable {I X : Type} [Fintype I] [LinearOrder I]

omit [LinearOrder I] in
/-- Choose a color unused among at most one child per move label. -/
theorem spare_exists (z : I → Option ℕ) :
    ∃ k, k ≤ Fintype.card I ∧ ∀ i, z i ≠ some k := by
  let s := Finset.univ.image fun i => (z i).getD 0
  have h : s.card < (Finset.range (Fintype.card I + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (Finset.card_image_le.trans_eq Finset.card_univ)
  obtain ⟨k,hk,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  refine ⟨k,Nat.le_of_lt_succ (Finset.mem_range.mp hk),?_⟩
  intro i hi
  exact hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp [hi]⟩)

def spare (z : I → Option ℕ) := (spare_exists z).choose

def paintNext (z : I → I × ℕ) : ℕ :=
  spare (fun i => if (z i).1 = i then some (z i).2 else none)

def paint (g : I → X ≃ X) (a : X → I) : ℕ → X → ℕ
  | 0, _ => 0
  | k+1, x => paintNext fun i => (a ((g i).symm x), paint g a k ((g i).symm x))

/-- The data needed before choosing the three colors. -/
structure Ranked (I X : Type) where
  g : I → X ≃ X
  a : X → I
  r : X → ℕ
  hr : ∀ x, r x < r (parent g a x)

namespace Ranked

variable (D : Ranked I X)

abbrev f := parent D.g D.a

def greedy (x : X) := paint D.g D.a (D.r x + 1) x

theorem paint_agrees (b : ℕ → X → I) (hb : ∀ x, ∀ᶠ n in atTop, b n x = D.a x)
    (x : X) : ∀ᶠ n in atTop, ∀ k l, D.r x < k → D.r x < l →
      paint D.g (b n) k x = paint D.g D.a l x := by
  induction x using WellFounded.induction (measure D.r).wf with
  | h x ih =>
    suffices h : ∀ᶠ n in atTop, ∀ i : I, b n ((D.g i).symm x) = D.a ((D.g i).symm x) ∧
        (D.a ((D.g i).symm x) = i → ∀ k l, D.r x ≤ k → D.r x ≤ l →
          paint D.g (b n) k ((D.g i).symm x) = paint D.g D.a l ((D.g i).symm x)) by
      filter_upwards [h] with n hn
      rintro (_|k) (_|l) hk hl
      · omega
      · omega
      · omega
      rw [paint,paint,paintNext,paintNext]
      apply congrArg spare
      funext i
      simp only [(hn i).1]
      split
      · rename_i ha
        rw [(hn i).2 ha k l (by omega) (by omega)]
      · rfl
    apply eventually_all.mpr
    intro i
    by_cases h : D.a ((D.g i).symm x) = i
    · have he := D.hr ((D.g i).symm x)
      rw [parent_of_input (mem_inputs.mpr h)] at he
      filter_upwards [hb ((D.g i).symm x), ih _ he] with n hn h'
      exact ⟨hn, fun _ k l hk hl => h' k l (lt_of_lt_of_le he hk) (lt_of_lt_of_le he hl)⟩
    · filter_upwards [hb ((D.g i).symm x)] with n hn
      exact ⟨hn,fun h' => (h h').elim⟩

theorem paint_eq (x : X) (k : ℕ) (h : D.r x < k) : paint D.g D.a k x = D.greedy x := by
  obtain ⟨_,he⟩ := (D.paint_agrees (fun _ => D.a) (fun _ => Eventually.of_forall fun _ => rfl) x).exists
  exact he k (D.r x+1) h (Nat.lt_succ_self _)

theorem greedy_le (x : X) : D.greedy x ≤ Fintype.card I := by
  rw [greedy, paint, paintNext]
  exact (spare_exists _).choose_spec.1

theorem greedy_ne (x : X) : D.greedy x ≠ D.greedy (D.f x) := by
  let z := fun i : I => if D.a ((D.g i).symm (D.f x)) = i then
    some (paint D.g D.a (D.r (D.f x)) ((D.g i).symm (D.f x))) else none
  have h : (D.g (D.a x)).symm (D.f x) = x := (D.g (D.a x)).symm_apply_apply _
  have he : z (D.a x) = some (D.greedy x) := by
    simp only [z,h,ite_true,D.paint_eq x _ (D.hr x)]
  intro hc
  exact (spare_exists z).choose_spec.2 (D.a x) (he.trans (congrArg some hc))

theorem paint_limit (b : ℕ → X → I) (hb : ∀ x, ∀ᶠ n in atTop, b n x = D.a x)
    (x : X) : ∀ᶠ n in atTop, paint D.g (b n) n x = D.greedy x := by
  filter_upwards [D.paint_agrees b hb x,eventually_gt_atTop (D.r x)] with n hn h
  exact hn n _ h (Nat.lt_succ_self _)

end Ranked

theorem paint_borel [MeasurableSpace X] (g : I → X ≃ X) (a : X → I)
    (hg : ∀ i, Measurable (g i).symm) (ha : BorelChoice a) (n : ℕ) :
    BorelChoice (paint g a n) := by
  induction n with
  | zero =>
    intro y
    by_cases hy : 0 = y <;> simp [paint, hy]
  | succ n ih =>
    exact (borel_table (fun x i => (a ((g i).symm x),paint g a n ((g i).symm x)))
      (fun i => (ha.prod ih).pre (hg i))).comp paintNext

theorem paint_local [TopologicalSpace X] (g : I → X ≃ X) (a : X → I)
    (hg : ∀ i, Continuous (g i).symm) (ha : IsLocallyConstant a) (n : ℕ) :
    IsLocallyConstant (paint g a n) := by
  induction n with
  | zero =>
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun _ => Eventually.of_forall fun _ => rfl
  | succ n ih =>
    exact (local_table (fun x i => (a ((g i).symm x),paint g a n ((g i).symm x)))
      (fun i => (ha.prodMk ih).comp_continuous (hg i))).comp paintNext

end Paper7.Auto

