import Paper7.RecurrentGameBase
import Paper7.RecurrentExterior

/-! # Paper 7 §6.1. Natural-number coding of the two half-trees

A move codes stars on the entire finite ball up through its round.
Each coordinate is read once, at the precise reveal time assigned to it.
Padding at the other coordinates is ignored.
-/

noncomputable section
open Function Set Classical Paper2.EdgeGame
namespace Paper7.Recurrent.Game

abbrev Round (n r : ℕ) := ↥{p : Γ × ℕ | reveal n p.1 p.2 ≤ r}

theorem codes (n r : ℕ) : ∃ f : ℕ → Round n r → Star, Surjective f := by
  let : Finite (Round n r) := (finite_round n r).to_subtype
  let : Nonempty Star := ⟨blank⟩
  exact exists_surjective_nat _

def decode (n r : ℕ) : ℕ → Round n r → Star := (codes n r).choose

def encode (n r : ℕ) := surjInv (show Surjective (decode n r) from (codes n r).choose_spec)

def stream (n : ℕ) (z : Raw) : Play ℕ := fun r => encode n r (fun p => z p.val)

def read (n : ℕ) (u : Play ℕ) : Raw := fun p =>
  decode n (reveal n p.1 p.2) (u (reveal n p.1 p.2)) ⟨p,show reveal n p.1 p.2 ≤ reveal n p.1 p.2 from le_rfl⟩

theorem read_stream (n : ℕ) (z : Raw) : read n (stream n z) = z := by
  funext p
  let r := reveal n p.1 p.2
  have h := surjInv_eq (show Surjective (decode n r) from (codes n r).choose_spec)
    (fun a => z a.val)
  exact congrFun h ⟨p,show reveal n p.1 p.2 ≤ r from le_rfl⟩

def join (n : ℕ) (a : Slot) (u v : Play ℕ) : Raw := fun p =>
  if Away a p.1 then read n u p else read n v (edge (rev a) * p.1,p.2)

theorem read_cont (n : ℕ) (p : Γ × ℕ) : Continuous (fun u => read n u p) := by
  let r := reveal n p.1 p.2
  exact (continuous_of_discreteTopology
    (f := fun k : ℕ => decode n r k ⟨p,show reveal n p.1 p.2 ≤ reveal n p.1 p.2 from le_rfl⟩)).comp (show Continuous (fun u : Play ℕ => u r) from continuous_apply _)

theorem join_cont (n : ℕ) (a : Slot) : Continuous (Function.uncurry (join n a)) := by
  apply continuous_pi
  intro p
  simp only [Function.uncurry,join]
  by_cases h : Away a p.1
  · simp only [ite_eq_left h]
    exact (read_cont _ _).comp continuous_fst
  · simp only [ite_eq_right h]
    exact (read_cont _ _).comp continuous_snd

theorem join_rev (n : ℕ) (a : Slot) (u v : Play ℕ) :
    join n (rev a) v u = translate (join n a u v) (edge a) := by
  funext p
  simp only [join,translate,rev_invol a,edge_rev a,inv_mul_cancel_left]
  have h := away_opposite (rev a) p.1
  rw [rev_invol a] at h
  rw [h]
  split_ifs <;> simp_all

theorem join_copy (n : ℕ) (a : Slot) (z : Raw) :
    ∃ u : Play ℕ, ∀ v : Play ℕ, ∀ x, Away a x → ∀ i, join n a u v (x,i) = z (x,i) := by
  refine ⟨stream n z,fun _ x hx i => ?_⟩
  simp only [join,ite_eq_left hx,read_stream]

end Paper7.Recurrent.Game