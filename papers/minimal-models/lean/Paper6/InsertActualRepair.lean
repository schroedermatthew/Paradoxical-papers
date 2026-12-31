import Paper6.InsertActual
import Paper6.FlowSimultaneous

/-! # §9.3. A uniform repair for the changed marks of a row

The support of the tentative replacement is bounded using just the
changed centers. The old short paths and the incident counts (14)
supply the hypotheses of the balancing argument. Compactness gives
one finite support and uniform short paths for finitely many pairs.
-/

noncomputable section
namespace Paper6.Flow.Network
open Classical Finset Relation Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ E Z : Type} [Group Γ] {S : Finset Γ} {D : Proper S}
  {J : ℕ → Shape Γ} {M N : ℕ → Set Γ} {n i k : ℕ}
  {G : Network Γ E} {W : ℕ → Γ → E → ℤ} {C a : ℤ}

/-- Equations of the row, including the value on formal loops. -/
structure Solution (G : Network Γ E) (J : ℕ → Shape Γ) (M : ℕ → Set Γ)
    (n k : ℕ) (W : ℕ → Γ → E → ℤ) (C a : ℤ) (f : E → ℤ) : Prop where
  valid : G.valid C f
  loops : ∀ e, G.src e = G.dst e → f e = 0
  div : ∀ x, G.divergence f x = a
  fits : G.Fits J M n k W f

theorem fits_change {f u : E → ℤ}
    (fit : G.Fits J N n k W f) (ch : G.changes (protectedAt J N k n) f u) :
    G.Fits J N n k W u := by
  intro i ki hi g hg e t
  have eq : f e = u e := by
    by_contra h
    obtain ⟨s,d,_⟩ := ch.2 e h
    exact t.elim (fun x => s ⟨i,ki,hi,g,hg,x⟩) (fun x => d ⟨i,ki,hi,g,hg,x⟩)
  exact eq.symm.trans (fit i ki hi g hg e t)

theorem loops_change {f u : E → ℤ}
    (old : ∀ e, G.src e = G.dst e → f e = 0)
    (loops : ∀ i, k ≤ i → i < n → ∀ g ∈ N i,
      ∀ e, G.Touch J g i e → G.src e = G.dst e → W i g e = 0)
    (fit : G.Fits J N n k W (G.tentative J N n k W f))
    (ch : G.changes (protectedAt J N k n) (G.tentative J N n k W f) u) :
    ∀ e, G.src e = G.dst e → u e = 0 := by
  intro e h
  have eq : G.tentative J N n k W f e = u e :=
    by_contra fun ne => (ch.2 e ne).2.2 h
  rw [← eq]
  by_cases he : (G.requirements J N n k W e).Nonempty
  · obtain ⟨_,i,ki,hi,g,hg,s,_⟩ := he
    exact (fit i ki hi g hg e s).trans (loops i ki hi g hg e s h)
  exact (untouched he f).trans (old e h)

/-- No mark yet at scale n. This includes first entry of the row k = n. -/
theorem empty_top (J : ℕ → Shape Γ) (k : ℕ) (mh : M n = ∅) :
    protectedAt J M k n = protectedAt J M k (n+1) := by
  ext x
  constructor
  · rintro ⟨i,ki,hi,g,hg,h⟩
    exact ⟨i,ki,Nat.lt_succ_of_lt hi,g,hg,h⟩
  rintro ⟨i,ki,hi,g,hg,h⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
  · exact ⟨i,ki,lt,g,hg,h⟩
  exact (Set.notMem_empty g (mh ▸ hg)).elim

theorem extend_fits {f : E → ℤ} (old : G.Fits J M n k W f) (mh : M n = ∅) :
    G.Fits J M (n+1) k W f := by
  intro i ki hi g hg
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
  · exact old i ki lt g hg
  exact (Set.notMem_empty g (mh ▸ hg)).elim

theorem restrict_geo (hr : Geometry D J (n+1)) : Geometry D J n where
  one i hi := hr.one i (Nat.lt_succ_of_lt hi)
  inner i hi := hr.inner i (Nat.lt_succ_of_lt hi)
  gap i hi := hr.gap i (Nat.lt_succ_of_lt hi)
  diam i hi := hr.diam i (Nat.lt_succ_of_lt hi)
  mono i j le hj := hr.mono i j le (Nat.lt_succ_of_lt hj)
  radius i hi := hr.radius i (Nat.lt_succ_of_lt hi)

variable [TopologicalSpace Z] [CompactSpace Z] [Countable E]

/-- For one row the old stage map and the insertion of marks determine
a continuous flow at the new stage. In particular one needs neither a
tentative assignment nor a uniform bound on its support as input. -/
theorem repair_marks {A : Z → Network Γ E}
    {M N : Z → ℕ → Set Γ} {f : Z → E → ℤ} {F : Finset Γ} {p h : ℕ} {η : ℝ}
    (hr : Geometry D J (n+1))
    (prev : ∀ z, Separated D J (M z) n) (empty : ∀ z, M z n = ∅)
    (hs : ∀ z, Separated D J (N z) (n+1))
    (cl : ∀ i g, IsClopen {z | g ∈ N z i})
    (same : ∀ z, ∀ i < n+1, ∀ g ∉ F, g ∈ M z i ↔ g ∈ N z i)
    (step : ∀ z e, D.d ((A z).src e) ((A z).dst e) ≤ 1)
    (rev : ∀ z t, (A z).rev = (A t).rev)
    (src : ∀ e, IsLocallyConstant fun z => (A z).src e)
    (out : ∀ x, IsLocallyConstant fun z => (A z).out x)
    (comp : ∀ z t, (A z).component = (A t).component)
    (esc : ∀ z, (A z).escapes) (one : ∀ z, (A z).oneEnd)
    (he : ∀ z, ((A z).counts (step z)).Expands η)
    (hc : ∀ z, ∀ i < n+1, ∀ g ∈ N z i, Incident ((A z).counts (step z)) (hole J g i) h)
    (hl : 1 < η - 2*h) (pos : 0 < C) (bound : |a| ≤ C)
    (cf : Continuous f) (old : ∀ z, (A z).Solution J (M z) n k W C a (f z))
    (paths : ∀ z, (A z).short C (protectedAt J (M z) k n) (f z)
      (max 1 ((range n).sup fun i => (J i).B.card)) p)
    (pat : ∀ z, (A z).Patterns J (N z) (n+1) k W C a)
    (loops : ∀ z i, k ≤ i → i < n+1 → ∀ g ∈ N z i,
      ∀ e, (A z).Touch J g i e → (A z).src e = (A z).dst e → W i g e = 0) :
    let P := fun z => protectedAt J (M z) k n
    let Q := fun z => protectedAt J (N z) k (n+1)
    ∃ u : Z → E → ℤ, Continuous u ∧
      (∀ z, (A z).Solution J (N z) (n+1) k W C a (u z)) ∧
      (∃ K : Finset Γ, F ⊆ K ∧ ∀ z, ∀ x ∉ K, (A z).agree (P z) (Q z) (f z) (u z) x) ∧
      ∀ L : Finset (Γ × Γ), ∃ r, ∀ z, ∀ b ∈ L, b.1 ∉ Q z →
        b.2 ∈ (A z).exterior (Q z) b.1 →
        Reach ((A z).free C (Q z) (u z)) r b.1 b.2 := by
  let P := fun z => protectedAt J (M z) k n
  let Q := fun z => protectedAt J (N z) k (n+1)
  let T := F.biUnion fun g => (D.finite g (span J (n+1) + 1)).toFinset
  have outside (z : Z) (x : Γ) (hx : x ∉ T) (i) (hi : i < n+1) (g)
      (d : D.d g x ≤ span J (n+1) + 1) : g ∈ M z i ↔ g ∈ N z i :=
    same z i hi g (fun hg => hx (mem_biUnion.mpr ⟨g,hg,(Set.Finite.mem_toFinset _).mpr d⟩))
  let v := fun z => (A z).tentative J (N z) (n+1) k W (f z)
  have fit (z : Z) : (A z).Fits J (N z) (n+1) k W (v z) :=
    (pat z).fits hr (hs z) (step z) _
  have off (z : Z) (e : E) (hx : (A z).src e ∉ T) : v z e = f z e :=
    unchanged hr (step z) (extend_fits (old z).fits (empty z)) (fit z) e (outside z _ hx)
  have holes (z : Z) (x : Γ) (hx : x ∉ T) : x ∈ P z ↔ x ∈ Q z := by
    unfold P Q
    rw [empty_top J k (empty z)]
    exact protected_iff hr x (outside z x hx)
  let B : Tentative Z Γ E := {
    G := A, P := Q, C := C, k := a, f := v, T := T, rev := rev, src := src, out := out
    protectedSite := protected_local hr cl
    values := tentative_local hr cl step rev src cf
    valid := fun z => (pat z).bounded (old z).valid (fit z)
    off := by
      intro z x hx
      rw [← (old z).div x]
      exact sum_congr rfl fun e h => off z e (by rwa [((A z).mem x e).mp h]) }
  have expand (z) : (A z).expands C a (Q z) :=
    (A z).expands_of_good (step z) (protected14 hr (hs z) (he z) (hc z) k).1 hl pos bound
  obtain ⟨u,cu,ok,⟨K,hK⟩,r⟩ := B.one_insertion P f comp
    (fun z => small_marks (restrict_geo hr) (prev z) (step z) k) esc one paths
    (fun z => (old z).valid) (fun z => (old z).div)
    (fun z => (pat z).inside (fit z)) off holes expand
  refine ⟨u,cu,fun z => ⟨(ok z).1,loops_change (old z).loops (loops z) (fit z) (ok z).2.1,
    (ok z).2.2,fits_change (fit z) (ok z).2.1⟩,⟨F ∪ (T ∪ K),subset_union_left,?_⟩,r⟩
  intro z x hx
  refine ⟨holes z x (fun h => hx (mem_union_right _ (mem_union_left _ h))),?_⟩
  rintro e rfl
  exact Eq.symm (by_contra fun ne => hx (mem_union_right _ (mem_union_right _ (hK z e ne).1)))

end Paper6.Flow.Network
