import Paper5.ShapeCombine
import Paper5.ExteriorRepair
import Paper5.ExteriorWiden

/-! # The finite-stage construction for groups in §14

After the compact family of single insertions is prepared, choose
separation large enough both for short paths and for all the local
marking tests. The last radius can then be raised to cover every site.
-/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley

variable {G Z : Type} [Group G] [Countable G] {S : Finset G} {k : ℕ} {H : ℤ}
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [ZeroDimensionalSpace Z]
  [MulAction G Z] [ContinuousConstSMul G Z]
  {D : Proper S} {J : ℕ → Shape G} {F : ℕ → Space S k H} {n : ℕ}
  {A : Z → Set (Mark G)} {a : Z → G → SiteData G} {l : ℝ}

theorem step_pre (hf : Paper1.IsFreeAction G Z) (amb : Ambient S)
    (hr : Ready D J (H : ℝ) l (n+1))
    (hh : History D J F (n+1)) (ha : Family D J F n A a)
    (hl : (k : ℝ) < l - loss J (n+1)) (hlp : 0 < l) (hH : l < H) :
    ∃ (V : Z → Set (Mark G)) (d : Z → G → SiteData G) (s q : ℕ),
      (∀ z, Partial D J F n (V z) (d z)) ∧ (∀ z x, ∃ v, (v,n) ∈ V z ∧ D.d x v ≤ s) ∧
      (∀ p, IsClopen {z | p ∈ V z}) ∧ (∀ (g : G) z x i, (x,i) ∈ V (g • z) ↔ (g⁻¹*x,i) ∈ V z) ∧
      Continuous d ∧ (∀ (g : G) z x, d (g • z) x = d z (g⁻¹*x)) ∧
      ∀ z, Short S H (reserved (d z)) (flow (d z)) (largest J (n+1)) q := by
  obtain ⟨B,b,ρ,hb,cb,hc,cb',hd,same,routes⟩ := repair_one amb hr hh ha hl hlp hH
  let holes (z : Z) : Holes S (reserved (a z)) (largest J n) := by
    rw [(ha.draws z).region_eq]
    exact routingHoles (hr.prefix (Nat.le_succ _)) (ha.placed z).scattered
  obtain ⟨p,short⟩ := ha.short
  obtain ⟨s₀,q,ok⟩ := simultaneous D hf a b ha.cont cb' ha.eqv
    (fun z => (ha.draws z).solves) (fun z => (hd z).solves)
    same holes short routes (largest J (n+1))
  let s := max s₀ (2*ρ + 6*span J (n+1))
  obtain ⟨N,d,cd,ed,sol,sh,out,ins⟩ := ok s (le_max_left _ _)
  obtain ⟨V,cl,mv,h,cov⟩ := combine hr ha hb cb hc hd same N (le_max_right _ _) sol out ins
  exact ⟨V,d,s,q,h,cov,cl,mv,cd,ed,sh⟩

theorem step (hf : Paper1.IsFreeAction G Z) (amb : Ambient S)
    (hr : Ready D J (H : ℝ) l (n+1))
    (hh : History D J F (n+1)) (ha : Family D J F n A a)
    (hl : (k : ℝ) < l - loss J (n+1)) (hlp : 0 < l) (hH : l < H) :
    ∃ (K : ℕ → Shape G) (B : Z → Set (Mark G)) (b : Z → G → SiteData G), (∀ i < n, K i = J i) ∧ (K n).B = (J n).B ∧
      (K n).inner = (J n).inner ∧ (K n).δ = (J n).δ ∧
      Ready D K (H : ℝ) l (n+1) ∧ Family D K F (n+1) B b := by
  obtain ⟨V,d,s,q,h,cov,cl,mv,cd,ed,sh⟩ := step_pre hf amb hr hh ha hl hlp hH
  obtain ⟨K,e,hB,hΛ,hδ,hK,fam⟩ := widen hr h cov cl mv cd ed sh
  exact ⟨K,V,d,e,hB,hΛ,hδ,hK,fam⟩

end Paper5.Reduction.Shapes
