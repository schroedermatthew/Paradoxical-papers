import LampQueries.Faces
import LampQueries.Remarks
import LampQueries.Summary
import LampQueries.HalfSum
import LampQueries.Corollary
import LampQueries.Statements
import LampQueries.Visits
import LampQueries.Length
import LampQueries.Resampling

/-! # A nondegenerate instance and failure tests -/
open Finset LampSpeed.Phase
open scoped Classical
noncomputable section
namespace LampQueries.Audit

abbrev Board := Fin 4 → Fin 16

def box : Law Board where
  w _ := 1/65536
  pos _ := by norm_num
  total := by norm_num [Fintype.card_fun]

def g (u : Board) : W :=
  ⟨∑ i : Fin 4, Finsupp.single (i.val:ℤ) ((u i).val:ℤ),0⟩

theorem rotate (j : Fin 4) (r : Fin 16) (u : Board) (safe : (u j).val + r.val < 16) :
    g (u + Pi.single j r) = lampMove j.val r.val * g u := by
  apply Lamp.ext
  · rw [mul_lamps]
    simp only [lampMove,g,Nat.cast_one,one_mul]
    have add (i : Fin 4) :
        Finsupp.single (i.val:ℤ) (((u + (Pi.single j r : Board)) i).val:ℤ) =
          (if i = j then Finsupp.single (j.val:ℤ) (r.val:ℤ) else 0) +
          Finsupp.single (i.val:ℤ) ((u i).val:ℤ) := by
      by_cases e : i = j
      · subst i
        simp only [Pi.add_apply,Pi.single_eq_same,Fin.val_add,Nat.mod_eq_of_lt safe,
          Nat.cast_add,Finsupp.single_add,ite_true]
        simp [add_comm]
      · simp [e,Pi.single_eq_of_ne]
    simp_rw [add,sum_add_distrib]
    simp
  · rfl

theorem upper (j : Fin 4) : box.prob (fun u => 13 ≤ (u j).val) = 3/16 := by
  let E := Equiv.piSplitAt j (fun _ => Fin 16)
  unfold Law.prob
  rw [← E.symm.sum_comp,Fintype.sum_prod_type]
  have sheet (x : Fin 16) (v : {i : Fin 4 // i ≠ j} → Fin 16) :
      E.symm (x,v) j = x := by
    have e := congrArg Prod.fst (E.apply_symm_apply (x,v))
    exact e
  simp only [sheet,box,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  norm_num [Fin.sum_univ_succ]

def sample (u : Board) : Sample := ⟨{g u},singleton_nonempty _⟩

theorem tested : box.spectral 4 sample := by
  intro j hj r hr A
  let i : Fin 4 := ⟨j,hj⟩
  let v : Fin 16 := ⟨r,by omega⟩
  let E := Equiv.addRight (Pi.single i v : Board)
  apply le_trans (b := box.prob (fun u => A (push (lampMove j r) (sample u))) +
    box.prob (fun u => 13 ≤ (u i).val))
  · unfold Law.prob
    conv_lhs => rw [← Equiv.sum_comp E]
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    have w : box.w (E u) = box.w u := rfl
    rw [w]
    by_cases h : 13 ≤ (u i).val
    · split_ifs <;> norm_num [box]
    have eq : sample (E u) = push (lampMove j r) (sample u) := by
      apply Subtype.ext
      have e : g (E u) = lampMove j r * g u := rotate i v u (by unfold v; simp; omega)
      simp [sample,push,e]
    simp [eq,h]
  rw [upper]
  linarith

theorem radius :
    3*4*((4:ℝ)-1)/16 ≤ box.avg (fun i => (wordLength (anchor (sample i)):ℝ)) :=
  (lemma5_wordLength (by decide) tested.project).2

/-- A constant position fails the move test already at n = 2. -/
theorem point_fails : ¬ box.Near 2 (fun _ => ()) (fun _ => (1:W)) := by
  intro h
  have a := h 0 (by decide) 1 (by decide) (fun _ x => x.lamps 0 = 0)
  have t := box.total
  simp [Law.prob,lampMove] at a
  linarith

/-- At the first admitted n = 4 a single rank supplies both lower
theorems, for instance at the odd modulus three. -/
theorem nonvacuous :
    ∃ u : X → ℤ, Rank u (1/8192) ∧ Lower 4 u ∧
      (∃ k, |ν.real (LampQueries.upper u k)-1/2| ≤ (1/8192)/2 ∧ Lower 4 (predBit k ∘ u)) ∧
      Lower 4 (modOut (m := 3) (by decide) ∘ u) := by
  have pos : 0 < (1:ℝ)/8192 := by norm_num
  have n : 4 = ⌊1/(2048*((1:ℝ)/8192))⌋₊ := by norm_num
  obtain ⟨u,_,_,_,r,c,_⟩ := theorem1_upper pos (by norm_num)
  obtain ⟨a,b⟩ := theorem1_rank r pos n (by decide)
  exact ⟨u,r,a,b,theorem1_cyclic (c 3 (by decide)).1 (by decide) pos n (by decide)⟩

theorem constant_fails : ¬ Rank (fun _ => 0) (1/2) ∧
    ¬ Cyclic (fun _ => (0:Fin 2)) (1/2) := by
  constructor <;> intro h <;> have v := h.2.1 <;> norm_num at v

end LampQueries.Audit

#print axioms LampQueries.lemma5_wordLength
#print axioms LampQueries.variation
#print axioms LampQueries.Law.spectral_of_expansion
#print axioms LampQueries.Law.spectral.fixed
#print axioms LampQueries.Law.spectral.radius
#print axioms LampQueries.Law.spectral.adaptive
#print axioms LampQueries.Law.hit_bound
#print axioms LampQueries.Law.depth_bound

#print axioms LampQueries.lemma3_cyclic
#print axioms LampQueries.lemma3_rank
#print axioms LampQueries.rank_threshold
#print axioms LampQueries.atom
#print axioms LampQueries.lemma4
#print axioms LampQueries.Law.Expansion.full
#print axioms LampQueries.lemma6
#print axioms LampQueries.Tree.trace
#print axioms LampQueries.Walsh.reveal
#print axioms LampQueries.Hard.depth
#print axioms LampQueries.theorem1_cyclic
#print axioms LampQueries.theorem1_rank
#print axioms LampQueries.theorem1_upper
#print axioms LampQueries.corollary2
#print axioms LampQueries.Random.measurable_Q
#print axioms LampQueries.Random.measurable_R
#print axioms LampQueries.Audit.nonvacuous
#print axioms LampQueries.Audit.constant_fails

#print axioms LampQueries.theorem1
#print axioms LampQueries.Law.lemma5_tv
#print axioms LampQueries.Box.separate
#print axioms LampQueries.Walsh.Spectrum.missing
#print axioms LampQueries.Strategy.cut_tree

#print axioms LampQueries.radius_iff
#print axioms LampQueries.empty_cycle
#print axioms LampQueries.many
#print axioms LampQueries.possible
#print axioms LampQueries.Fair.equal_key_exact

#print axioms LampQueries.inverse_error
#print axioms LampQueries.Box.exact_t
#print axioms LampQueries.Box.exact_a
