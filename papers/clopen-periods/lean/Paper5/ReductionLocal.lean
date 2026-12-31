import Paper5.ReductionChanges
import Paper5.ColorLocalRepair

/-! # Repair after one finite insertion (§14.3)

Changes of the holes and the prescribed flow are confined to a fixed
finite set. A continuous correction then exists with uniformly finite
support. For every finite list of endpoints the lengths of the resulting
free paths can be bounded independently of the parameter.
-/

namespace Paper5.Reduction
open Classical Cayley Set Topology Filter

variable {G Z : Type} [Group G] [TopologicalSpace Z] [CompactSpace Z]
  {S : Finset G} {P Q : Z → Set G} {m p : ℕ} {C k : ℤ}
  {f g : Z → G → G → ℤ}

omit [CompactSpace Z] in
theorem path_near (hc : Continuous g) (hq : ∀ x, IsClopen {z | x ∈ Q z})
    {v w : G} {z : Z} (h : FreePath S C (Q z) (g z) v w) :
    ∃ n : ℕ, ∀ᶠ t in 𝓝 z, Reach (FreeStep S C (Q t) (g t)) n v w := by
  induction h with
  | refl => exact ⟨0,Eventually.of_forall fun _ => Reach.refl _ _⟩
  | @tail x y _ e ih =>
    obtain ⟨xq,yq,s,hs,rfl,lt⟩ := e
    obtain ⟨n,hn⟩ := ih
    have ct : Continuous (fun t => g t x s) :=
      (continuous_apply s).comp ((continuous_apply x).comp hc)
    have op := isOpen_lt ct (continuous_const (y := C))
    refine ⟨n+1,?_⟩
    filter_upwards [hn,(hq x).isClosed.isOpen_compl.mem_nhds xq,
      (hq (x*s)).isClosed.isOpen_compl.mem_nhds yq,op.mem_nhds lt] with t walk a b c
    exact walk.next ⟨a,b,s,hs,rfl,c⟩

theorem path_bound (hc : Continuous g) (hq : ∀ x, IsClopen {z | x ∈ Q z})
    (paths : ∀ z, ∀ v ∉ Q z, ∀ w ∉ Q z, Connected S v w → FreePath S C (Q z) (g z) v w)
    (L : Set G) (hl : L.Finite) :
    ∃ n, ∀ z, ∀ v ∈ L, v ∉ Q z → ∀ w ∈ L, w ∉ Q z → Connected S v w →
      Reach (FreeStep S C (Q z) (g z)) n v w := by
  have bound (v w : G) : ∃ n : ℕ, ∀ z, v ∉ Q z → w ∉ Q z → Connected S v w →
      Reach (FreeStep S C (Q z) (g z)) n v w := by
    let R (n : ℕ) (t : Z) := v ∉ Q t → w ∉ Q t → Connected S v w →
      Reach (FreeStep S C (Q t) (g t)) n v w
    have localBound (z : Z) : ∃ n, ∀ᶠ t in 𝓝 z, R n t := by
      by_cases a : v ∈ Q z
      · refine ⟨0,?_⟩
        filter_upwards [(hq v).isOpen.mem_nhds a] with t h
        exact fun e => (e h).elim
      by_cases b : w ∈ Q z
      · refine ⟨0,?_⟩
        filter_upwards [(hq w).isOpen.mem_nhds b] with t h
        exact fun _ e => (e h).elim
      by_cases c : Connected S v w
      · obtain ⟨n,hn⟩ := path_near hc hq (paths z v a w b c)
        exact ⟨n,hn.mono fun _ h _ _ _ => h⟩
      · exact ⟨0,Eventually.of_forall fun _ _ _ h => (c h).elim⟩
    choose n hn using localBound
    choose U sub op mem using fun z => mem_nhds_iff.mp (hn z)
    obtain ⟨T,ht⟩ := isCompact_univ.elim_finite_subcover U op
      (fun z _ => mem_iUnion.mpr ⟨z,mem z⟩)
    obtain ⟨N,hN⟩ := (T.finite_toSet.image n).bddAbove
    refine ⟨N,fun z a b c => ?_⟩
    obtain ⟨t,ht',h⟩ := mem_iUnion₂.mp (ht (mem_univ z))
    exact (sub t h a b c).mono (hN (mem_image_of_mem _ ht'))
  choose n hn using bound
  obtain ⟨N,hN⟩ := ((hl.prod hl).image (fun p => n p.1 p.2)).bddAbove
  exact ⟨N,fun z v hv a w hw b c => (hn v w z a b c).mono
    (hN ⟨(v,w),⟨hv,hw⟩,rfl⟩)⟩


theorem repair_after_insert [Countable G]
    (a : Ambient S) (b : ∀ z, Holes S (P z) m)
    (short : ∀ z, Short S C (P z) (f z) m p)
    (valid : ∀ z, Valid S C (f z)) (div : ∀ z x, divAt S (f z) x = k)
    (hc : Continuous g) (hq : ∀ x, IsClopen {z | x ∈ Q z})
    (vg : ∀ z, Valid S C (g z)) (fixed : ∀ z, ∀ x ∈ Q z, divAt S (g z) x = k)
    {T : Finset G} (holes : ∀ z, ∀ x ∉ T, x ∈ P z ↔ x ∈ Q z)
    (same : ∀ z, ∀ x ∉ T, ∀ s ∈ S, g z x s = f z x s)
    {l : ℝ} (good : ∀ z, Good S (C : ℝ) l (Q z)) (hl : (k : ℝ) < l) (hk : 0 ≤ k) :
    ∃ h : Z → G → G → ℤ, Continuous h ∧
      (∃ F : Set G, F.Finite ∧ ∀ z, ∀ x ∉ F, ∀ s ∈ S, h z x s = f z x s) ∧
      (∀ z, Valid S C (h z) ∧ Modifies S (Q z) (g z) (h z) ∧ ∀ x, divAt S (h z) x = k) ∧
      ∀ L : Set G, L.Finite → ∃ n, ∀ z, ∀ v ∈ L, v ∉ Q z → ∀ w ∈ L, w ∉ Q z →
        Connected S v w → Reach (FreeStep S C (Q z) (h z)) n v w := by
  have cross (z : Z) : Crosses S C (Q z) (g z) := by
    let r := fun x s => if s ∈ S then g z x s else f z x s
    have small : {e : G × G | r e.1 e.2 ≠ f z e.1 e.2}.Finite := by
      apply (T.finite_toSet.prod S.finite_toSet).subset
      rintro ⟨x,s⟩ h
      by_cases t : s ∈ S
      · exact ⟨by_contra fun n => h ((ite_eq_left t).trans (same z x n s t)),t⟩
      · exact (h (ite_eq_right t)).elim
    have c := change_holes a.symm ((short z).crosses a (b z))
      T.finite_toSet (holes z) small
    intro v U sub i j
    apply (c v U sub i j).mono
    rintro ⟨x,s⟩ ⟨hx,hs,hy,lt⟩
    exact ⟨hx,hs,hy,by simpa [r,hs] using lt⟩
  have bal (z) := balance_change a.symm (valid z) (vg z) (div z) (fixed z) (same z)
  obtain ⟨h,ch,_,fin,ok,paths⟩ := continuous_repair a.symm g hc Q hq vg good hl hk cross bal
  refine ⟨h,ch,⟨_,T.finite_toSet.union (fin.image Prod.fst),?_⟩,ok,path_bound ch hq paths⟩
  intro z x hx s hs
  have e : h z x s = g z x s :=
    by_contra fun n => hx (.inr ⟨(x,s),⟨z,n⟩,rfl⟩)
  exact e.trans (same z x (fun t => hx (.inl t)) s hs)

end Paper5.Reduction
