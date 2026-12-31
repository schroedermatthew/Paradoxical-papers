import Paper7.TreeSpace
import Paper7.Classification

/-! # Paper 7, §§3.1, 4.1, 8.3. The rank map and recovery of all rooted balls -/

noncomputable section
open Function Set Paper7.Threshold Paper7.Ranks
open Paper7.Arrays.Example (Γ Alphabet step T)
open Paper2.Marks (walk)

namespace Paper7.TreeGame
variable {n : ℕ}

theorem tree_upper (n : ℕ) : ClopenEquiv (Γ n) (X n) (n+1) n :=
  ranks generator (fun x => (star x).out) (fun x => (star x).sizeOut)
    (local_star.comp Star.out) (fun x => (star x).inc) (fun x => (star x).sizeIn)
    (local_star.comp Star.inc) (fun x c => by rw [generator_turn]; exact linked x c)

def incList := sorted (fun x : X n => (star x).inc) (fun x => (star x).sizeIn)
def outList := sorted (fun x : X n => (star x).out) (fun x => (star x).sizeOut)

theorem rank_link (x : X n) (c : Palette n) :
    c ∈ range (incList x) ↔ c ∈ range (outList (generator c • x)) := by
  unfold incList outList
  rw [range_sorted,range_sorted,generator_turn]
  exact linked' x c

def inverseLabel : Code (Alphabet n) (X n) n (n+1) := fun p =>
  ((incList p.1 p.2).succ, (rule generator incList outList rank_link p).2)

theorem label_local : IsLocallyConstant (inverseLabel (n := n)) :=
  (local_rule generator incList outList rank_link
    (locally_sorted _ _ (local_star.comp Star.inc))
    (locally_sorted _ _ (local_star.comp Star.out))).comp fun p => (p.1.succ,p.2)

theorem label_bijective : Bijective (dispatch (Arrays.actionCode (step n) inverseLabel)) :=
  rank_bijection generator incList outList rank_link

def phi : X n → T n := Arrays.record (step n) inverseLabel label_bijective

theorem phi_continuous : Continuous (phi (n := n)) :=
  Arrays.continuous_record _ _ _ label_local

theorem phi_equivariant (g : Γ n) (x : X n) : phi (g • x) = g • phi x :=
  Arrays.equivariant _ _ _ g x

theorem phi_turn (c : Palette n) (x : X n) : phi (turn c x) = generator c • phi x := by
  rw [← generator_turn,phi_equivariant]

theorem recover_in {x y : X n} (h : phi x = phi y) :
    (star x).inc = (star y).inc := by
  have he : incList x = incList y := by
    ext i : 1
    have e := congrArg (fun z : T n => (z.val 1 i).1) h
    change (incList ((1 : Γ n)⁻¹ • x) i).succ = (incList ((1 : Γ n)⁻¹ • y) i).succ at e
    simpa using e
  have same := congrArg (fun u : Fin n ↪ Palette n => range u) he
  simp only [incList,range_sorted] at same
  exact Finset.coe_injective same

theorem recover_star {x y : X n} (h : phi x = phi y) : star x = star y := by
  have hi := recover_in h
  have ho : (star x).out = (star y).out := by
    ext c
    have same : phi (turn c x) = phi (turn c y) := by rw [phi_turn,phi_turn,h]
    rw [linked, linked y, recover_in same]
  generalize star x = u at *
  generalize star y = v at *
  cases u
  cases v
  simp_all only

theorem walk_star (x : X n) (w : List (Palette n)) : star (walk turn w x) = x.val w := by
  obtain ⟨y,rfl⟩ := onto x
  have he : walk turn w (forget y) = forget (walk (D n).turn w y) := by
    induction w with
    | nil => rfl
    | cons c w ih => exact (congrArg (turn c) ih).trans (turn_forget _ _)
  rw [he]
  exact congrArg Prod.fst ((D n).star_at y w)

/-- §8.3. Rerooting recovers the two color lists at every finite word. -/
theorem phi_injective : Injective (phi (n := n)) := by
  intro x y h
  apply Subtype.ext
  funext w
  rw [← walk_star,← walk_star,← smul_word,← smul_word]
  apply recover_star
  rw [phi_equivariant,phi_equivariant,h]

theorem phi_embedding : Topology.IsEmbedding (phi (n := n)) :=
  phi_continuous.isClosedEmbedding phi_injective |>.isEmbedding

end Paper7.TreeGame
