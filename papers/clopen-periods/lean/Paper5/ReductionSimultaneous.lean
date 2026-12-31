import Paper5.ReductionPatch

/-! # The simultaneous flow construction in §14.4 -/

namespace Paper5.Reduction
open Classical Cayley

variable {G Z : Type} [Group G] {S : Finset G} [TopologicalSpace Z] [MulAction G Z]
  [ContinuousConstSMul G Z] [CompactSpace Z] [T2Space Z] [ZeroDimensionalSpace Z]
  {C k : ℤ} {m p ρ : ℕ}

omit [Group G] [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z] [CompactSpace Z]
    [T2Space Z] [ZeroDimensionalSpace Z] in
theorem agrees_of_eq {a b : G → SiteData G} {x : G} (h : a x = b x) :
    Agrees (reserved a) (reserved b) (flow a) (flow b) x :=
  ⟨by change (a x).1 = true ↔ (b x).1 = true; rw [h],congrArg Prod.snd h⟩

theorem simultaneous (D : Proper S) (hf : Paper1.IsFreeAction G Z)
    (a b : Z → G → SiteData G) (ca : Continuous a) (cb : Continuous b)
    (ea : ∀ (g : G) z x, a (g • z) x = a z (g⁻¹*x))
    (ok : ∀ z, Solves S C k (a z)) (valid : ∀ z, Solves S C k (b z))
    (same : ∀ z x, ρ < D.d 1 x → b z x = a z x)
    (holes : ∀ z, Holes S (reserved (a z)) m)
    (short : ∀ z, Short S C (reserved (a z)) (flow (a z)) m p)
    (routes : ∀ L : Set G, L.Finite → ∃ n, ∀ z, ∀ v ∈ L, v ∉ reserved (b z) →
      ∀ w ∈ L, w ∉ reserved (b z) → Connected S v w →
        Reach (FreeStep S C (reserved (b z)) (flow (b z))) n v w)
    (t : ℕ) :
    ∃ s₀ q : ℕ, ∀ s ≥ s₀, ∃ (N : Centers D Z s) (d : Z → G → SiteData G),
      Continuous d ∧ (∀ (g : G) z x, d (g • z) x = d z (g⁻¹*x)) ∧
      (∀ z, Solves S C k (d z)) ∧
      (∀ z, Short S C (reserved (d z)) (flow (d z)) t q) ∧
      (∀ z x, (∀ i ∈ N.N z, ρ < D.d i x) → d z x = a z x) ∧
      ∀ z, ∀ i ∈ N.N z, ∀ x, D.d i x ≤ ρ → d z x = b (i⁻¹ • z) (i⁻¹*x) := by
  let R := ρ + p*(t+1) + 2*(t+1)
  obtain ⟨q,hq⟩ := routes _ (D.finite 1 R)
  refine ⟨2*ρ + p*(t+1) + q + 2*(t+1) + 1,max (p*(t+1)) q,fun s hs => ?_⟩
  obtain ⟨N⟩ := centers D hf s
  obtain ⟨d,cd,ed,out,ins⟩ := N.patch (show 2*ρ ≤ s by omega) a b ca cb ea
  let u (z : Z) (i : G) := shift i (b (i⁻¹ • z))
  have localEq (z i x) (l : ρ < D.d i x) : u z i x = a z x := by
    unfold u shift
    rw [same _ _ (by simpa using l.trans_eq (D.left i⁻¹ i x).symm),ea,inv_inv,
      mul_inv_cancel_left]
  refine ⟨N,d,cd,ed,?_,?_,out,ins⟩
  · intro z
    exact (ok z).patch D.toDistance (N.N z) (u z)
      (fun i _ => (valid _).shifted i)
      (fun i hi j hj ne => (show 2*ρ + 1 ≤ s by omega).trans_lt (N.sep z i hi j hj ne))
      (fun i _ => localEq z i) (out z) (ins z)
  · intro z
    apply simultaneous_short (ρ := ρ) D.toDistance (holes z) (short z) (N.N z)
      (fun i => reserved (u z i)) (fun i => flow (u z i))
    · intro i hi j hj ne
      exact (Nat.le_of_succ_le hs).trans_lt (N.sep z i hi j hj ne)
    · exact fun i _ x h => agrees_of_eq (localEq z i x h).symm
    · exact fun x h => agrees_of_eq (out z x h).symm
    · exact fun i hi x h => agrees_of_eq (ins z i hi x h).symm
    intro i _ x hx y hy near w
    have walk : Reach (Edge S) (t+1) (i⁻¹*x) (i⁻¹*y) := by
      generalize t+1 = n at w ⊢
      clear near hy
      induction n generalizing y with
      | zero => exact congrArg (i⁻¹ * ·) (show x = y from w)
      | succ n ih =>
        rcases w with w|⟨v,w,r,hr,rfl⟩
        · exact .inl (ih _ w)
        exact (ih _ w).next ⟨r,hr,mul_assoc _ _ _⟩
    have le (x : G) : D.d 1 (i⁻¹*x) = D.d i x := by simpa using D.left i⁻¹ i x
    have dy := (D.triangle i x y).trans (Nat.add_le_add near (reach_close D.toDistance w))
    apply move_route i (a := b (i⁻¹ • z))
    apply hq (i⁻¹ • z) _ _ hx _ _ hy (connected_of_reach walk)
    · change D.d 1 _ ≤ R
      rw [le]
      unfold R
      omega
    · change D.d 1 _ ≤ R
      rw [le]
      unfold R
      omega

end Paper5.Reduction
