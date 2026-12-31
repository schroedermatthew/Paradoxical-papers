import Paper8.ExampleEnds

/-! §§10.1, 10.4 and 11. The uniform probability on the first n
vertices on a directed path. A generator loses at most one match. -/

noncomputable section
open Finset Paper8.Plane Paper8.Sample
namespace Paper8.Ends

def walk (x : Space) : ℕ → Q
  | 0 => 1
  | n+1 => let g := walk x n; g * step (dir x g)

theorem local_walk (n : ℕ) : IsLocallyConstant (fun x => walk x n) := by
  induction n with
  | zero => exact IsLocallyConstant.const 1
  | succ n ih =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [ih.eventually_eq x,(local_dir (walk x n)).eventually_eq x] with y h k
    simp only [walk,h,k]

theorem shift {x : Space} {l : Letter} (h : dir x 1 = l) (n : ℕ) :
    walk x (n+1) = step l * walk ((step l)⁻¹ • x) n := by
  induction n with
  | zero => simp [walk,h]
  | succ n ih =>
    change walk x (n+1) * step (dir x (walk x (n+1))) = step l *
      (walk ((step l)⁻¹ • x) n * step (dir ((step l)⁻¹ • x) (walk ((step l)⁻¹ • x) n)))
    rw [ih,translate,inv_inv,mul_assoc]

private def Bounded (a : Q) (b : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Space), ∃ e : Equiv.Perm (Fin (n+1)),
    ∑ i, err (a * walk x i.val) (walk (a • x) (e i).val) ≤ b

private theorem forward {x : Space} {l : Letter} (h : dir (step l • x) 1 = l) (n : ℕ) :
    ∑ i : Fin (n+1), err (step l * walk x i.val)
      (walk (step l • x) (finRotate _ i).val) ≤ 1 := by
  apply rotate_cost (fun i => step l * walk x i.val) (fun i => walk (step l • x) i.val)
  rintro ⟨i,hi⟩ hi'
  simp only [finRotate_of_lt hi',shift h,inv_smul_smul]

private theorem generator (l : Letter) : Bounded (step l) 1 := by
  intro n x
  have h := edge x (step l)⁻¹ l
  rw [inv_mul_cancel] at h
  rcases h with h|h
  · exact ⟨finRotate _,forward (by rw [translate,mul_one,h]) _⟩
  · have h' := forward (x := step l • x) (l := flip l)
      (by rw [reverse,inv_smul_smul,h]) n
    rw [reverse,inv_smul_smul] at h'
    refine ⟨(finRotate _).symm,?_⟩
    rw [← Equiv.sum_comp (finRotate (n+1))]
    refine le_trans (sum_le_sum (fun i _ => ?_)) h'
    rw [(finRotate (n+1)).symm_apply_apply,err,err,inv_mul_eq_iff_eq_mul,eq_comm]

private theorem combine {a c : Q} {b d : ℝ}
    (ha : Bounded a b) (hc : Bounded c d) : Bounded (a*c) (b+d) := by
  intro n x
  obtain ⟨e,he⟩ := hc n x
  obtain ⟨f,hf⟩ := ha n (c • x)
  refine ⟨e.trans f,?_⟩
  rw [← Equiv.sum_comp e] at hf
  refine le_trans ?_ (add_le_add hf he)
  rw [← sum_add_distrib]
  refine sum_le_sum (fun i _ => ?_)
  rw [Equiv.trans_apply,mul_assoc,mul_smul]
  unfold err
  split_ifs <;> norm_num
  grind

/-- §10.1. Each additional letter contributes at most one mismatch. -/
private theorem cost (w : List Letter) :
    Bounded (freeEquiv (FreeGroup.mk w)) w.length := by
  induction w with
  | nil =>
    change Bounded (freeEquiv 1) ((0 : ℕ) : ℝ)
    rw [map_one, Nat.cast_zero]
    exact fun n x => ⟨Equiv.refl _,by simp [err]⟩
  | cons l w h =>
    change Bounded (freeEquiv (FreeGroup.mk [l] * FreeGroup.mk w)) _
    rw [map_mul, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    exact combine (generator l) h

theorem word_cost (g : Q) (n : ℕ) (x : Space) :
    ∃ e : Equiv.Perm (Fin (n+1)), ∑ i,
      err (g * walk x i.val) (walk (g • x) (e i).val) ≤
        ((freeEquiv.symm g).toWord.length : ℝ) := by
  have h := cost (freeEquiv.symm g).toWord
  rw [FreeGroup.mk_toWord, freeEquiv.apply_symm_apply] at h
  exact h n x

private theorem each (g : Q) : ∃ b, Bounded g b :=
  ⟨_,word_cost g⟩

theorem good : Good Q Space := by
  intro L ε hε
  choose b hb using each
  obtain ⟨M,hM⟩ := (L.finite_toSet.image b).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt (M/ε)
  rw [div_lt_iff₀ hε] at hn
  refine ⟨Fin (n+1),inferInstance,inferInstance,fun i x => walk x i.val,fun _ => local_walk _,?_⟩
  intro g hg x
  obtain ⟨e,he⟩ := hb g n x
  refine ⟨e,he.trans_lt ((hM (Set.mem_image_of_mem b hg)).trans_lt ?_)⟩
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  linarith

end Paper8.Ends
