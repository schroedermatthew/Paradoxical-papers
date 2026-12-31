import Paper5.ShapeWindow

/-!
# Enlarging the last covering radius (§14.4)

The separation needed for parallel insertions is known only after
repairing at the origin. Increase the last covering radius and its
bookkeeping size together. This preserves every local list and every
outer-hole separation already checked at the provisional radius.
-/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset

variable {G Z : Type} [Group G] {S : Finset G} {k : ℕ} {H : ℤ}
  {D : Proper S} {J : ℕ → Shape G} {F : ℕ → Space S k H} {n s q : ℕ}
  {C l : ℝ} {V : Z → Set (Mark G)} {d : Z → G → SiteData G}

theorem widen [TopologicalSpace Z] [MulAction G Z]
    (hr : Ready D J C l (n+1)) (h : ∀ z, Partial D J F n (V z) (d z))
    (cov : ∀ z x, ∃ v, (v,n) ∈ V z ∧ D.d x v ≤ s)
    (cl : ∀ p, IsClopen {z | p ∈ V z})
    (mv : ∀ (g : G) z x i, (x,i) ∈ V (g • z) ↔ (g⁻¹*x,i) ∈ V z)
    (cd : Continuous d) (ed : ∀ (g : G) z x, d (g • z) x = d z (g⁻¹*x))
    (sh : ∀ z, Short S H (reserved (d z)) (flow (d z)) (largest J (n+1)) q) :
    ∃ K, (∀ i < n, K i = J i) ∧ (K n).B = (J n).B ∧ (K n).inner = (J n).inner ∧
      (K n).δ = (J n).δ ∧ Ready D K C l (n+1) ∧ Family D K F (n+1) V d := by
  let Y : Shape G := { J n with R := (J n).R + s, q := (J n).q + s }
  let K := Function.update J n Y
  have e (i) (hi : i < n) : K i = J i := Function.update_of_ne hi.ne _ _
  have en : K n = Y := Function.update_self _ _ _
  have B (i) : (K i).B = (J i).B := by
    by_cases he : i = n
    · subst i; rw [en]
    rw [show K i = J i from Function.update_of_ne he _ _]
  have I (i) : (K i).inner = (J i).inner := by
    by_cases he : i = n
    · subst i; rw [en]
    rw [show K i = J i from Function.update_of_ne he _ _]
  have L (i) : (K i).L = (J i).L := by
    by_cases he : i = n
    · subst i; rw [en]
    rw [show K i = J i from Function.update_of_ne he _ _]
  have hn := Nat.lt_succ_self n
  have ready : Ready D K C l (n+1) := by
    apply ((hr.prefix hn.le).transfer e).succ
    · rw [B]; exact hr.one n hn
    · rw [B]; exact hr.good n hn
    · rw [en]; exact hr.diam n hn
    · rw [B,I]; exact (hr.inner n hn).transfer e le_rfl
    · rw [en]; exact hr.pos n hn
    · rw [en]; exact hr.a_bound n hn
    · rw [en]; exact hr.b_bound n hn
    · rw [en]; exact hr.a_gap n hn
    · rw [en]; exact hr.b_gap n hn
    · intro i hi; rw [L,L]; exact hr.mono i n hi.le hn
    · rw [en,Q_eq e le_rfl]
      exact (hr.radius n hn).trans (Nat.le_add_right _ _)
    · rw [width,en,Q_eq e le_rfl]
      have hs := hr.size n hn
      unfold width at hs
      simp only [Y,T] at hs ⊢
      omega
  have eq (z i) : descendants K (V z) i = descendants J (V z) i := by
    simp only [descendants,branch,I]
  have size : largest K (n+1) = largest J (n+1) := by
    simp only [largest,B]
  refine ⟨K,e,B n,I n,by rw [en],ready,?_,cl,mv,cd,ed,?_,q,by rw [size]; exact sh⟩
  · intro z
    refine ⟨fun p hp => ⟨Nat.zero_le _,(h z).bounds p hp⟩,?_,?_⟩
    · intro p hp t ht ne
      simpa only [Apart,hole,L,B] using (h z).far p hp t ht ne
    · intro i _ hi x
      rw [eq]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · rw [e i lt]
        exact (h z).cover i lt x
      · obtain ⟨v,hv,dx⟩ := cov z x
        rw [en]
        exact ⟨v,member_desc hv,dx.trans (Nat.le_add_left _ _)⟩
  · intro z
    refine ⟨?_,(h z).solves,?_⟩
    · simpa only [region,hole,B] using (h z).region_eq
    · intro p hp
      rw [B]
      exact (h z).copies _ hp

end Paper5.Reduction.Shapes
