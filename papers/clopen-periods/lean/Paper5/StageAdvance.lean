import Paper5.StageFamily

/-!
# Advancing the one-ended stages

The margin l is midway between k and the capacity. At each stage
we spend half the remaining allowance. The size of the new buffer
is fixed only after the shape and its finite list have been chosen.
-/
noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley

variable {G Z : Type} [Group G] {S : Finset G} {k : ℕ} {H : ℤ}
  [TopologicalSpace Z] [MulAction G Z] {D : Proper S} {l : ℝ}

def Insertions (Z : Type) [TopologicalSpace Z] [MulAction G Z]
    (D : Proper S) (H : ℤ) (k : ℕ) (l : ℝ) : Prop :=
  ∀ {J : ℕ → Shape G} {F : ℕ → Space S k H} {n : ℕ}
    {A : Z → Set (Mark G)} {a : Z → G → SiteData G},
    Ready D J (H : ℝ) l (n+1) → History D J F (n+1) →
    Family D J F n A a → (k : ℝ) < l - loss J (n+1) →
    ∃ (K : ℕ → Shape G) (B : Z → Set (Mark G)) (b : Z → G → SiteData G), (∀ i < n, K i = J i) ∧ (K n).B = (J n).B ∧
      (K n).inner = (J n).inner ∧ (K n).δ = (J n).δ ∧
      Ready D K (H : ℝ) l (n+1) ∧ Family D K F (n+1) B b

theorem retained_advances (amb : Ambient S) (hl : (k : ℝ) < l) (e : 2*l = k + (H : ℝ))
    (ins : Insertions Z D H k l) : Advances (retained (k := k) (H := H) Z D l) := by
  rintro _ ⟨J,F,n,A,a,hr,hh,hsmall,ha,rfl⟩ O ho ⟨f,hfo,m,hm⟩
  obtain ⟨N,hN⟩ := finite_test ho.isOpen hfo
  have hp : 0 < l := (Nat.cast_nonneg _).trans_lt hl
  have hH : 0 ≤ (H : ℝ) := by linarith
  have hx (U : Finset G) : (1 : ℝ) * U.card ≤ boundary S U := by
    rw [one_mul]
    exact amb.boundary_ge U
  have room : l + loss J n < H * (1 : ℝ) := by linarith
  obtain ⟨B,Λ,one,sub,good,ok,hw,cov⟩ :=
    new_shape amb.symm hH hx hr hm.1 room hp le_rfl N
  let δ := (l - loss J n - (k : ℝ))/2
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨K,ek,rk,b,inner,ed,_⟩ := choose_shape hr one good ok δ hd 0 0
  let L := Function.update F n f
  have e' (i : ℕ) (hi : i < n) : L i = F i := Function.update_of_ne hi.ne _ _
  have en : L n = f := Function.update_self _ _ _
  have small : (k : ℝ) < l - loss K (n+1) := by
    rw [loss_succ ek ed]
    unfold δ
    linarith
  obtain ⟨R,U,u,re,rb,ri,rd,rr,fa⟩ :=
    ins rk (hh.succ ek e' b inner en cov hm hw) (ha.transfer ek e') small
  have eq (i : ℕ) (hi : i < n) := (re i hi).trans (ek i hi)
  have hs : (k : ℝ) < l - loss R (n+1) := by
    rw [loss_succ eq (rd.trans ed),← loss_succ ek ed]
    exact small
  have hist := hh.succ eq e' (rb.trans b) (ri.trans inner) en cov hm hw
  refine ⟨_,⟨R,L,n+1,U,u,rr,hist,hs,fa,rfl⟩,restrict_stage eq e',fun w hw' => ?_⟩
  obtain ⟨g,_,hit⟩ := hits (n := n) (F := L) (N := N) (O := O)
    (by rw [en]; exact hN) (by rwa [rb,b]) (Nat.lt_succ_self _) hw'
  exact ⟨g,hit⟩

end Paper5.Reduction.Shapes
