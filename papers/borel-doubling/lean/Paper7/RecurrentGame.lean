import Paper7.RecurrentGameReply
import Paper7.RecurrentExteriorPlay
import Paper7.RecurrentExteriorLegal

/-! # Paper 7 §§6.1, 6.4–6.5. Simultaneous games on a finite interior

The center-facing plays are legal by induction on the round. Consequently
each exterior strategy forces its bound at the same decorated tree. A
nonfree realization would force an extreme score at an exit of its ray.
-/

noncomputable section
open Set Function Classical Paper2.EdgeGame
namespace Paper7.Recurrent.Game
variable {n k : ℕ} {V : Finset Γ} {z x : Raw}
variable (P : FreeScores n k) (D : Direction.Compass n)

def sends (n : ℕ) (z : Raw) (b : Boundary V) : Prop :=
  b.slot ∈ (z (b.base,level n b.slot)).out

def gets (n : ℕ) (z : Raw) (b : Boundary V) : Prop :=
  rev b.slot ∈ (z (b.base,level n b.slot)).inc

def Played (t : Γ → ℤ) (z x : Raw) (b : Boundary V) : Prop :=
  Reply P D b.slot (sends n z b) (gets n z b) (t b.base) (translate x b.base)

theorem assemble (hn : 2 ≤ n) (c : Connected V) (h : Interior n V z) (t : Γ → ℤ) :
    ∃ x : Raw, (∀ v ∈ V, ∀ i, x (v,i) = z (v,i)) ∧
      ∀ b : Boundary V, Played P D t z x b := by
  choose τ ok using fun b : Boundary V =>
    strategy P D hn b.slot (sends n z b) (gets n z b)
      (h.sep b.base b.base_mem _ b.slot) (t b.base)
  obtain ⟨x,e,f⟩ := simultaneous_join (n := n) c z τ
  refine ⟨x,e,fun b => ?_⟩
  obtain ⟨u,hu⟩ := f b
  unfold Played
  rw [← hu]
  exact ok b u

theorem complete (c : Connected V) (h : Interior n V z)
    (e : ∀ v ∈ V, ∀ i, x (v,i) = z (v,i)) {t : Γ → ℤ}
    (run : ∀ b : Boundary V, Played P D t z x b) (b : Boundary V) :
    CompletePlay n b.slot (sends n z b) (gets n z b) (translate x b.base) := by
  have all : ∀ r, ∀ u : Boundary V,
      Good n (rev u.slot) (gets n z u) (sends n z u) (translate x u.tip) r := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro d
      have g := (run d).safe r (inside_good c h e r ih d)
      rw [across_trans] at g
      exact g
  refine ⟨fun r => inside_good c h e r (fun j _ => all j) b,fun r => ?_⟩
  rw [across_trans]
  exact all r b

theorem resolve (hn : 2 ≤ n) (c : Connected V) (h : Interior n V z) (t : Γ → ℤ) :
    ∃ y : Z n, (∀ v ∈ V, ∀ i, y.val (v,i) = z (v,i)) ∧
      ∀ b : Boundary V, reward P D b.slot (t b.base - delta y b.base b.slot) (b.base⁻¹ • y)
        ≤ bill P D b.slot (sends n z b) (gets n z b) (t b.base) := by
  obtain ⟨x,e,run⟩ := assemble P D hn c h t
  have full := complete P D c h e run
  have valid : x ∈ Limit n (plan n) := by
    obtain ⟨v,hv⟩ := Infinite.exists_notMem_finset V
    obtain ⟨b,_⟩ := Boundary.exists_outer c hv
    have hy : translate (translate x b.base) b.base⁻¹ = x := by
      funext a
      simp [translate]
    have g (i : ℕ) : Legal n i (plan n i) (translate (translate x b.base) b.base⁻¹) :=
      ((full b).point.property i).translate _
    rw [hy] at g
    exact g
  let y : Z n := ⟨x,valid⟩
  refine ⟨y,e,fun b => ?_⟩
  have he : (full b).point = b.base⁻¹ • y := by
    apply Subtype.ext
    change translate x b.base = translate x (b.base⁻¹)⁻¹
    rw [inv_inv]
  have amount := (run b).paid (full b)
  have hd : rise b.slot (b.base⁻¹ • y) = delta y b.base b.slot := by
    simp only [rise,delta,shift,inv_inv,mul_one]
  rw [he,hd] at amount
  exact amount

theorem finish (hn : 2 ≤ n) (c : Connected V) (h : Interior n V z) (t : Γ → ℤ) :
    ∃ y : Z n, y ∈ freePart n ∧ (∀ v ∈ V, ∀ i, y.val (v,i) = z (v,i)) ∧
      ∀ b : Boundary V, P.F b.slot (t b.base - delta y b.base b.slot) (b.base⁻¹ • y)
        ≤ bill P D b.slot (sends n z b) (gets n z b) (t b.base) := by
  obtain ⟨y,e,amount⟩ := resolve P D hn c h t
  have fy : y ∈ freePart n := by
    by_contra notFree
    obtain ⟨b,hb⟩ := D.leaves c notFree
    have extreme := amount b
    rw [reward,ite_eq_right (Direction.off notFree b.base⁻¹),ite_eq_left hb] at extreme
    exact (not_lt.mpr extreme) (bill_lt P D hn _ _ _ _)
  refine ⟨y,fy,e,fun b => ?_⟩
  have le := amount b
  rwa [reward,ite_eq_left (free_invariant b.base⁻¹ fy)] at le

theorem values (hn : 2 ≤ n) (P : FreeScores n k) : Nonempty (Values P) := by
  obtain ⟨D⟩ := Direction.exists_compass n
  refine ⟨fun a => val P D a True,fun a => val P D a False,anti P D,
    fun a ha q => ?_,fun a q hq => ?_,fun a q hq => ?_,?_⟩
  · exact ⟨value_zero P D hn a _ q (P.off a ha q),value_zero P D hn a _ q (P.off a ha q)⟩
  · exact ⟨value_zero P D hn a _ q (fun x => P.low a q x hq),
      value_zero P D hn a _ q (fun x => P.low a q x hq)⟩
  · exact ⟨value_high P D a _ q hq,value_high P D a _ q hq⟩
  · intro V z c h t
    obtain ⟨y,f,e,pay⟩ := finish P D hn c h t
    refine ⟨y,f,e,fun v hv a ha => ?_⟩
    have le := pay ⟨(v,a),hv,ha⟩
    by_cases ho : a ∈ (z (v,level n a)).out <;>
      by_cases hi : rev a ∈ (z (v,level n a)).inc <;>
        simpa only [bill,sends,gets,Boundary.base,Boundary.slot,ho,hi,ite_true,ite_false] using le

end Paper7.Recurrent.Game
