-- Changed from the original in github.com/RayjunWang/Solvable, commit f77a9a1. See README.md.
import SolvableProof.Quotient

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace SolvableHyperfinite
open scoped Classical

open MetabelianHyperfinite
open scoped Pointwise IsMulCommutative
universe u v
variable {Γ G J : Type u} {X : Type v} [Group Γ] [Group G] [Group J]
  [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  {D : Sys Γ X} {H : Sys.Home D} {V : X → Prop}
  {π : Γ →* J} {φ : Γ →* G} {ρ : G →* J} {m n : ℕ}

namespace Parallel
open Sys Charts
variable [Countable Γ] [MeasurableEq X] [Countable J]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableEq J]
  {p q s t k b : ℕ} {i : Bool} {x y z : X} {a f g l : Γ} {u w : J}

variable {C : Config D π} {r : ℕ} {α β γ : X × J}

/-- A return test asks whether a prescribed set meets the return subgroup.
Its set must be invariant under conjugation by horizontal translations. -/
structure Target (π : Γ →* J) where
  set : Set Γ
  conj : ∀ ⦃g l⦄, g ∈ π.ker → l ∈ set → g*l*g⁻¹ ∈ set

namespace Target

variable (T : Target π)

/-- If an element of the set returns, then some element of the set returns with bound `p`. If the
set is finite, then all its returning elements return with bound `p`. -/
def quick (D : Sys Γ X) (p : ℕ) (x : X) :=
  ((∃ l ∈ T.set, l ∈ D.K x) → ∃ l ∈ T.set, D.J p x l x) ∧
    (T.set.Finite → ∀ l ∈ T.set, l ∈ D.K x → D.J p x l x)

theorem bm (p : ℕ) : BM (T.quick D p) :=
  ((BM.ex (r := fun x g => g ∈ T.set ∧ g ∈ D.K x)
    (fun g => (BM.const _).conj ((D.br_goes g).pull measurable_id measurable_id))).imp
    (BM.ex (fun g => (BM.const _).conj ((D.br_j _ g).pull measurable_id measurable_id)))).conj
  ((BM.const _).imp (BM.all fun g => (BM.const _).imp
    (((D.br_goes g).pull measurable_id measurable_id).imp
      ((D.br_j _ g).pull measurable_id measurable_id))))

theorem eventually (D : Sys Γ X) (x : X) : ∃ b, ∀ p ≥ b, T.quick D p x := by
  have some : ∃ b, ∀ p ≥ b, (∃ l ∈ T.set, l ∈ D.K x) → ∃ l ∈ T.set, D.J p x l x := by
    by_cases h : ∃ l ∈ T.set, l ∈ D.K x
    · obtain ⟨l,hl,he⟩ := h
      obtain ⟨b,hb⟩ := (show D.Goes x l x from he).cost
      exact ⟨b,fun _ hp _ => ⟨l,hl,hb.mono hp⟩⟩
    · exact ⟨0,fun _ _ e => (h e).elim⟩
  have all : ∃ b, ∀ p ≥ b, T.set.Finite → ∀ l ∈ T.set, l ∈ D.K x → D.J p x l x := by
    by_cases fin : T.set.Finite
    · have h (l : Γ) : ∃ b, l ∈ D.K x → D.J b x l x := by
        by_cases e : l ∈ D.K x
        · obtain ⟨b,hb⟩ := (show D.Goes x l x from e).cost
          exact ⟨b,fun _ => hb⟩
        · exact ⟨0,fun k => (e k).elim⟩
      choose b hb using h
      exact ⟨fin.toFinset.sup b,fun p hp _ l hl k => (hb l k).mono
        ((Finset.le_sup (fin.mem_toFinset.mpr hl)).trans hp)⟩
    · exact ⟨0,fun _ _ k => (fin k).elim⟩
  obtain ⟨b,hb⟩ := some
  obtain ⟨c,hc⟩ := all
  exact ⟨max b c,fun p hp => ⟨hb p ((le_max_left _ _).trans hp),hc p ((le_max_right _ _).trans hp)⟩⟩

theorem push (h : T.quick D p x) (e : D.J b x g y) (hg : g ∈ π.ker) :
    T.quick D (b+p+b) y := by
  have back {l : Γ} (hl : l ∈ T.set) (he : l ∈ D.K y) :
      g⁻¹*l*g ∈ T.set ∧ g⁻¹*l*g ∈ D.K x := by
    have h' : D.Goes y l y := he
    have hl' := T.conj (π.ker.inv_mem hg) hl
    rw [inv_inv] at hl'
    have hm : D.Goes x (g⁻¹*l*g) x := by
      simpa only [mul_assoc] using (e.goes.join h').join e.goes.rev
    exact ⟨hl',hm⟩
  constructor
  · rintro ⟨l,hl,he⟩
    obtain ⟨f,hf,hj⟩ := h.1 ⟨_,back hl he⟩
    exact ⟨_,T.conj hg hf,by simpa only [mul_assoc] using (e.rev.join hj).join e⟩
  · intro fin l hl he
    have hj := h.2 fin _ (back hl he).1 (back hl he).2
    simpa [mul_assoc] using (e.rev.join hj).join e

theorem longer (h : T.quick D p x) (he : p ≤ q) : T.quick D q x := by
  refine ⟨fun a => ?_,fun fin l hl hk => (h.2 fin l hl hk).mono he⟩
  obtain ⟨l,hl,hj⟩ := h.1 a
  exact ⟨l,hl,hj.mono he⟩

def point [IsMulCommutative π.ker] (g : π.ker) : Target π where
  set := {g.val}
  conj := by
    intro a l ha hl
    have h : l = g.val := hl
    have hc : a*g.val = g.val*a := congrArg Subtype.val (mul_comm (⟨a,ha⟩ : π.ker) g)
    change a*l*a⁻¹ = _
    rw [h,hc,mul_inv_cancel_right]

def fiber (φ : Γ →* G) (h : π.ker ≤ φ.ker) (u : G) : Target π where
  set := {g | φ g = u}
  conj := by
    intro a l ha hl
    have e : φ a = 1 := h ha
    change φ (a*l*a⁻¹) = u
    simp [e,show φ l = u from hl]

end Target

namespace Run

variable (R : Run C) (T : ℕ → Target π)

def tests (i : Bool) : R.Entries i where
  val p j α := ∃ x, R.W i p (x,1) α ∧ (T j).quick D p x
  bm := by
    intro p j
    apply D.toAmbient.exists_of (f := Prod.fst) measurable_fst
    · exact fun _ _ e => D.toAmbient.rev ((R.W i p).ambient e.1)
    · exact fun _ hf => ((R.W i p).br.pull (hf.prodMk measurable_const)
        measurable_id).conj ((T j).bm _ |>.pull hf)
  same := by
    rintro p j α β he ⟨x,hx,h⟩
    exact ⟨x,(R.W _ _).join hx he,h⟩

def cost (p : ℕ) := (R.day p).B.b + p + (R.day p).B.b

theorem necessary {j : ℕ} (h : (R.tests T i).val p j (y,1)) :
    (T j).quick D (R.cost p) y := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨g,hg,he⟩ := (R.day p).B.slot i hx
  rw [C.at_one,C.at_one] at he
  exact (T j).push h he (band_le hg)

theorem sufficient (i : Bool) (j : ℕ) (x : X) (v : J) :
    ∃ a, ∀ p ≥ a, R.bit i p (x,v) → (R.tests T i).val p j (x,v) := by
  obtain ⟨b,hb⟩ := (T j).eventually D (C.σ v • x)
  let d := D.L.len (C.σ v)+1
  refine ⟨b+d+C.L.len v,?_⟩
  intro p hp h
  have hv : v ∈ C.addr p := (C.mem _ _).mpr
    (le_trans (by omega : C.L.len v ≤ p)
      (le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) p) (reach_room (b := 0)
        (Nat.zero_le _) (by omega : p^2 ≤ p^2))))
  have h' := R.lifted (i := i) (u := 1) (by unfold d at *; omega : 0 < p)
    ((act D (C.σ v) x).mono (by unfold d at *; omega : D.L.len (C.σ v)+1 ≤ p))
    (C.root p) (by rwa [C.lift,one_mul]) (Or.inl ⟨v,h⟩)
  rw [C.lift,one_mul] at h'
  exact ⟨_,(R.W i p).rev h',hb p (by omega)⟩

end Run

end Parallel
end SolvableHyperfinite
