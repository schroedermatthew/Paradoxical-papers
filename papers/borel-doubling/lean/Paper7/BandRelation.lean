import Paper7.BandLinksBase
import Paper7.BundleMeasure

/-! # Paper 7, §12.3. The measurable interior edge relation -/

noncomputable section
open Paper7.Barrier Paper7.Threshold Paper7.Bundle Classical Function Set MeasureTheory
namespace Paper7.TreeGame.Port
variable {n : ℕ}

scoped instance listMeas : MeasurableSpace (List Bool) := ⊤
scoped instance listSingle : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

instance borelSample (n : ℕ) : StandardBorelSpace (Ω n) := by
  have h : MeasurableSet {p : Key n × ℝ | 0 ≤ p.2 ∧ p.2 < weight n p.1} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_of_countable (weight n)).comp measurable_fst))
  exact h.standardBorel

namespace Templates
variable (P : Templates n)

def Adj (c : Palette n) (x y : Ω n) := P.Link c x y ∨ P.Link c y x

theorem meas_label : Measurable P.label :=
  (measurable_of_countable (fun k : Key n => P.s k.1 k.2)).comp measurable_subtypeVal.fst

theorem meas_link (c : Palette n) : MeasurableSet {z : Ω n × Ω n | P.Link c z.1 z.2} := by
  have mk : Measurable (key (n := n)) := measurable_subtypeVal.fst
  have mt : Measurable (time (n := n)) := measurable_subtypeVal.snd
  have place (j : ℕ) : Measurable (fun x : Ω n => time x + j * W n (word x)) :=
    mt.add (measurable_const.mul ((measurable_of_countable (weight n)).comp mk))
  have ms : Measurable (fun z : Ω n × Ω n => (key z.1,key z.2)) :=
    (mk.comp measurable_fst).prodMk (mk.comp measurable_snd)
  let R (b : Bool) (j k : ℕ) (a : Key n × Key n) :=
    a.2.1 = b :: a.1.1 ∧ j < m n b ∧ k < up n a.2.1 ∧
      c = (P.input b j a.1.2).succ ∧ c = (P.output k a.2.2).succ
  simp only [Link,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k => ?_
  have mr := ((Set.to_countable {a | R b j k a}).measurableSet.preimage ms).inter
    (measurableSet_eq_fun ((place j).comp measurable_fst) ((place k).comp measurable_snd))
  convert mr using 1
  ext z
  simp only [mem_ofPred_eq,mem_inter_iff,mem_preimage,Function.comp_apply,R,word,off,and_assoc]

theorem meas_adj (c : Palette n) : MeasurableSet {z : Ω n × Ω n | P.Adj c z.1 z.2} :=
  (P.meas_link c).union ((P.meas_link c).preimage (measurable_snd.prodMk measurable_fst))

theorem jumps (c : Palette n) (f : Ω n → Ω n) (h : ∀ x, P.Adj c x (f x) ∨ f x = x) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ x, (f x).val.2 - x.val.2 ∈ D := by
  let F := fun z : (ℕ × List Bool) × (ℕ × List Bool) =>
    z.1.1 * W n z.1.2 - z.2.1 * W n z.2.2
  refine ⟨insert 0 (range F),(countable_range F).insert _,fun x => ?_⟩
  change time (f x) - time x ∈ _
  rcases h x with (⟨b,j,k,_,_,_,_,_,eq⟩|⟨b,j,k,_,_,_,_,_,eq⟩)|eq
  · exact Or.inr ⟨((j,word x),(k,word (f x))),by dsimp [F]; linarith⟩
  · exact Or.inr ⟨((k,word x),(j,word (f x))),by dsimp [F]; linarith⟩
  · rw [eq,sub_self]
    exact Set.mem_insert _ _

end Templates
end Paper7.TreeGame.Port
