import Mathlib.Order.Lattice.Nat
import Paper6.MarkOuter

/-! # Incident edges and components in (14), §5.4 -/

noncomputable section
namespace Paper6
open Classical Finset Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ : Type} [Group Γ] {S : Finset Γ} {D : Proper S} {G : EdgeCounts D}
  {J : ℕ → Shape Γ} {M : ℕ → Set Γ} {n k h Δ : ℕ} {η : ℝ}

/-- (E1) at the witness, by testing a singleton. -/
theorem witness_bound {A : Finset Γ} (hd : G.Bounded Δ) (ha : G.Good (η-2) A)
    (hh : (Δ : ℝ) - η + 2 ≤ 2*h) {v : Γ} (hv : v ∉ A) :
    G.into v A ≤ h := by
  have e := ha {v} (by simpa using hv)
  have d := hd.boundary_le {v}
  simp only [card_singleton,mul_one,Nat.cast_one,EdgeCounts.edges,sum_singleton] at e d
  have dd : (G.boundary {v} : ℝ) ≤ Δ := by exact_mod_cast d
  exact_mod_cast (show (G.into v A : ℝ) ≤ h by linarith)

def Incident (G : EdgeCounts D) (P : Set Γ) (h : ℕ) : Prop :=
  ∀ v, v ∉ P → G.into v P ≤ h

theorem Incident.good {P : Set Γ} (he : G.Expands η) (hc : Incident G P h) :
    G.Good (η - 2*h) P := by
  intro U hu
  have le : G.edges U P ≤ h * U.card := by
    simpa [EdgeCounts.edges,mul_comm] using sum_le_sum (s := U) (fun x hx => hc x (hu x hx))
  have : (G.edges U P : ℝ) ≤ h * (U.card : ℝ) := by exact_mod_cast le
  linarith [he U]

/-- (14) at finite stages. The set reachable inside P from x
lies in one outer hole. -/
theorem protected14 (hr : Geometry D J n) (hs : Separated D J M n) (he : G.Expands η)
    (hc : ∀ i < n, ∀ g ∈ M i, Incident G (hole J g i) h) (k : ℕ) :
    G.Good (η - 2*h) (protectedAt J M k n) ∧ Incident G (protectedAt J M k n) h ∧
    ∀ x ∈ protectedAt J M k n, ∃ A : Finset Γ,
      A.card ≤ (range n).sup (fun i => (J i).B.card) ∧
      ∀ y, Relation.ReflTransGen
        (fun v w => G.mult v w ≠ 0 ∧ w ∈ protectedAt J M k n) x y → y ∈ A := by
  have incident : Incident G (protectedAt J M k n) h := by
    intro x hx
    by_cases near : ∃ y ∈ protectedAt J M k n, G.mult x y ≠ 0
    · obtain ⟨y,hy,e⟩ := near
      obtain ⟨i,hk,g,ho,hy'⟩ := (byOuter hr hs).mp hy
      have sub (z : Γ) (hz : z ∈ hole J g i) : z ∈ protectedAt J M k n :=
        (byOuter hr hs).mpr ⟨i,hk,g,ho,hz⟩
      apply le_trans _ (hc i ho.1 g ho.2.1 x (fun h => hx (sub x h)))
      apply le_of_eq
      refine G.into_congr _ fun z ez => ⟨fun hz => ?_,sub z⟩
      obtain ⟨j,_,u,hu,hz'⟩ := (byOuter hr hs).mp hz
      have d := D.triangle y x z
      rw [D.symm y x] at d
      have eq := outer_close hr hs ho hu hy' hz'
        (by have := G.short e; have := G.short ez; omega)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact hz'
    · have eq : G.into x (protectedAt J M k n) = 0 := by
        apply sum_eq_zero
        intro y _
        split
        · rename_i hy
          exact by_contra fun e => near ⟨y,hy,e⟩
        rfl
      rw [eq]
      exact Nat.zero_le _
  refine ⟨incident.good he,incident,fun x hx => ?_⟩
  obtain ⟨i,_,g,ho,hx'⟩ := (byOuter hr hs).mp hx
  refine ⟨hole J g i,?_,fun y path => ?_⟩
  · rw [hole_card]
    exact le_sup (f := fun j => (J j).B.card) (mem_range.mpr ho.1)
  induction path with
  | refl => exact hx'
  | tail _ step ih =>
    obtain ⟨j,_,u,hu,hy⟩ := (byOuter hr hs).mp step.2
    have eq := outer_close hr hs ho hu ih hy ((G.short step.1).trans (by decide))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact hy


/-- The limit in (14). Only finitely many neighbors of x are relevant,
so one finite stage suffices for the entire incident count. -/
theorem protected14_limit (k : ℕ) (he : G.Expands η)
    (hc : ∀ n, Incident G (protectedAt J M k n) h) :
    G.Good (η - 2*h) (⋃ n, protectedAt J M k n) ∧
    Incident G (⋃ n, protectedAt J M k n) h := by
  suffices a : Incident G (⋃ n, protectedAt J M k n) h from ⟨a.good he,a⟩
  intro v hv
  let P := ⋃ n, protectedAt J M k n
  let F := (D.finite v 1).toFinset.filter fun w => w ∈ P
  have e : ∀ w : F, ∃ n, (w : Γ) ∈ protectedAt J M k n := fun w =>
    Set.mem_iUnion.mp (mem_filter.mp w.2).2
  choose t ht using e
  let N := univ.sup t
  refine le_trans ?_ (hc N v (fun h => hv (Set.mem_iUnion.mpr ⟨N,h⟩)))
  apply le_of_eq
  refine G.into_congr v fun w hw => ⟨fun h => ?_,fun h => Set.mem_iUnion.mpr ⟨N,h⟩⟩
  let u : F := ⟨w,mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (G.short hw),h⟩⟩
  obtain ⟨i,hk,hi,g,hg,hw'⟩ := ht u
  exact ⟨i,hk,hi.trans_le (le_sup (f := t) (mem_univ u)),g,hg,hw'⟩

end Paper6
