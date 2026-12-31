import Paper5.Plant

/-!
# Meeting the clopen sets one at a time

A stage is allowed to discard a clopen set or force all orbits to
visit it. The intersection is then minimal.
-/

namespace Paper5.Insert
open Set Topology TopologicalSpace

variable {Γ W : Type} [Group Γ] [TopologicalSpace W] [MulAction Γ W]
  [ContinuousConstSMul Γ W]

omit [ContinuousConstSMul Γ W] in
theorem minimal_chain [CompactSpace W] [MetrizableSpace W] [TotallyDisconnectedSpace W]
    {I : Type} (i₀ : I) (Y : I → SubMulAction Γ W)
    (closed : ∀ i, IsClosed (Y i : Set W)) (ne : ∀ i, (Y i : Set W).Nonempty)
    (step : ∀ i, ∀ O : Set W, IsClopen O → (O ∩ (Y i : Set W)).Nonempty →
      ∃ j, (Y j : Set W) ⊆ (Y i : Set W) ∧ ∀ y ∈ (Y j : Set W), ∃ g : Γ, g⁻¹ • y ∈ O) :
    ∃ (a : ℕ → I) (X : SubMulAction Γ W),
      a 0 = i₀ ∧ (∀ n, (Y (a (n+1)) : Set W) ⊆ (Y (a n) : Set W)) ∧
      (X : Set W) = ⋂ n, (Y (a n) : Set W) ∧
      (X : Set W).Nonempty ∧ IsClosed (X : Set W) ∧ MulAction.IsMinimal Γ X := by
  classical
  have : Countable (Clopens W) := Clopens.countable_iff_secondCountable.mpr inferInstance
  obtain ⟨O,full⟩ := exists_surjective_nat (Clopens W)
  have advance (n : ℕ) (i : I) : ∃ j, (Y j : Set W) ⊆ (Y i : Set W) ∧
      (((O n : Set W) ∩ (Y j : Set W)).Nonempty →
        ∀ y ∈ (Y j : Set W), ∃ g : Γ, g⁻¹ • y ∈ (O n : Set W)) := by
    by_cases h : ((O n : Set W) ∩ (Y i : Set W)).Nonempty
    · obtain ⟨j,hj,hh⟩ := step i _ (O n).isClopen h
      exact ⟨j,hj,fun _ => hh⟩
    exact ⟨i,subset_rfl,fun e => (h e).elim⟩
  choose advanceFn hn hh using advance
  let a : ℕ → I := Nat.rec i₀ advanceFn
  let X : SubMulAction Γ W := {
    carrier := ⋂ n, (Y (a n) : Set W)
    smul_mem' := by
      intro g w hw
      exact mem_iInter.mpr fun n => (Y (a n)).smul_mem g (mem_iInter.mp hw n) }
  have dec (n : ℕ) : (Y (a (n+1)) : Set W) ⊆ (Y (a n) : Set W) := hn n (a n)
  have hX : (X : Set W).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (Y (a n) : Set W)) dec (fun n => ne _) (closed _).isCompact (fun _ => closed _)
  refine ⟨a,X,rfl,dec,rfl,hX,isClosed_iInter (fun n => closed (a n)),⟨?_⟩⟩
  intro x
  apply dense_iff_inter_open.mpr
  intro T ht ht'
  obtain ⟨U,hu,rfl⟩ := isOpen_induced_iff.mp ht
  obtain ⟨y,hy⟩ := ht'
  obtain ⟨V,hV,hyV,hVU⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
    (show y.val ∈ U from hy) hu
  obtain ⟨n,hn'⟩ := full ⟨V,hV⟩
  have e : (O n : Set W) = V := by rw [hn']; rfl
  obtain ⟨g,hg⟩ := hh n (a n) ⟨y.val, e.symm ▸ hyV, mem_iInter.mp y.property (n+1)⟩
    x.val (mem_iInter.mp x.property (n+1))
  rw [e] at hg
  exact ⟨g⁻¹ • x, hVU hg, g⁻¹, rfl⟩

variable {A B S : Type} [TopologicalSpace A] [MulAction Γ A] [ContinuousConstSMul Γ A]
  [TopologicalSpace B] [MulAction Γ B] [ContinuousConstSMul Γ B]
  [TopologicalSpace S] [MulAction Γ S]

/-- A stage codes an invariant subset of a possibly noncompact space
into a fixed compact space. Only the closure of the image is retained. -/
structure Stage (Γ S W : Type) [Group Γ] [TopologicalSpace S] [MulAction Γ S]
    [TopologicalSpace W] [MulAction Γ W] (U : ℝ → Set S) where
  r : ℝ
  pos : 0 < r
  le : r ≤ 1
  f : C(S,W)
  eqv : ∀ (g : Γ) x, f (g • x) = g • f x

/-- Pass from arbitrary positive error margins to the compact limit.
The same stage maps preserve the period and every finite charge. -/
theorem realize [CompactSpace W] [MetrizableSpace W] [TotallyDisconnectedSpace W]
    [Nonempty A] (U : ℝ → Set S)
    (inv : ∀ r, ∀ (g : Γ) x, x ∈ U r → g • x ∈ U r)
    (seed : C(A,S)) (seed_eq : ∀ (g : Γ) x, seed (g • x) = g • seed x)
    (inside : ∀ r > 0, ∀ a, seed a ∈ U r)
    (init : C(S,W)) (ini : ∀ (g : Γ) x, init (g • x) = g • init x)
    (push : ∀ r > 0, r ≤ 1 → ∀ O : Set S, IsOpen O → (O ∩ U r).Nonempty →
      ∃ t > 0, t ≤ 1 ∧ ∃ T : C(S,S), (∀ (g : Γ) x, T (g • x) = g • T x) ∧
        MapsTo T (U t) (U r) ∧ ∃ H : Finset Γ, ∀ x ∈ U t, ∃ g ∈ H, g⁻¹ • T x ∈ O)
    (proj : C(W,B)) (eq : ∀ (g : Γ) x, proj (g • x) = g • proj x)
    (same : period Γ A = period Γ B) :
    ∃ X : SubMulAction Γ W, IsClosed (X : Set W) ∧ (X : Set W).Nonempty ∧
      (X : Set W) ⊆ closure (init '' U 1) ∧ MulAction.IsMinimal Γ X ∧
      period Γ X = period Γ B ∧
      ∀ (R : Type) [AddCommGroup R] [One R] [Finite R], Charge Γ A R → Nonempty (Charge Γ X R) := by
  let Y : Stage Γ S W U → SubMulAction Γ W := fun i => {
    carrier := closure (i.f '' U i.r)
    smul_mem' := by
      intro g w hw
      refine map_mem_closure (continuous_const_smul g) hw ?_
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨g • x,inv i.r g x hx,i.eqv g x⟩ }
  let start : Stage Γ S W U := ⟨1,one_pos,le_rfl,init,ini⟩
  let f (i : Stage Γ S W U) : C(A, Y i) :=
    ⟨fun a => ⟨i.f (seed a),subset_closure (mem_image_of_mem _ (inside i.r i.pos a))⟩,
      (i.f.continuous.comp seed.continuous).subtype_mk _⟩
  have hf (i : Stage Γ S W U) (g : Γ) (a : A) : f i (g • a) = g • f i a := by
    apply Subtype.ext
    change i.f (seed (g • a)) = g • i.f (seed a)
    rw [seed_eq,i.eqv]
  have step (i : Stage Γ S W U) (O : Set W) (ho : IsClopen O)
      (meet : (O ∩ (Y i : Set W)).Nonempty) :
      ∃ j, (Y j : Set W) ⊆ (Y i : Set W) ∧ ∀ y ∈ (Y j : Set W), ∃ g : Γ, g⁻¹ • y ∈ O := by
    obtain ⟨w,hw,hwi⟩ := meet
    obtain ⟨_,ho',x,hx,rfl⟩ := mem_closure_iff.mp
      (show w ∈ closure (i.f '' U i.r) from hwi) O ho.isOpen hw
    obtain ⟨t,ht,ht',T,hT,hm,H,hH⟩ :=
      push i.r i.pos i.le _ (ho.isOpen.preimage i.f.continuous) ⟨x,ho',hx⟩
    let j : Stage Γ S W U := ⟨t,ht,ht',i.f.comp T,fun g y => by
      simp only [ContinuousMap.comp_apply,hT,i.eqv]⟩
    refine ⟨j,closure_mono ?_,?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨T y,hm hy,rfl⟩
    have hits : ∀ y ∈ j.f '' U j.r, ∃ g ∈ H, g⁻¹ • y ∈ O := by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨g,hg,h⟩ := hH y hy
      exact ⟨g,hg,by change g⁻¹ • i.f (T y) ∈ O; rw [← i.eqv]; exact h⟩
    intro y hy
    obtain ⟨g,_,hg⟩ := StageLimit.hits_closure ho.isClosed hits y hy
    exact ⟨g,hg⟩
  obtain ⟨a,X,h₀,hd,hl,hne,hc,hmin⟩ := minimal_chain start Y
    (fun _ => isClosed_closure) (fun i => ⟨_,(f i (Classical.arbitrary A)).property⟩) step
  refine ⟨X,hc,hne,?_,hmin,?_,?_⟩
  · rw [hl]
    exact (iInter_subset (fun n => (Y (a n) : Set W)) 0).trans (by rw [h₀]; exact subset_rfl)
  · exact StageLimit.period_of_maps (Y := fun n => Y (a n)) (fun _ => isClosed_closure) hd hl
      (fun n => f (a n)) (fun n => hf (a n))
      ⟨fun x : X => proj x,proj.continuous.comp continuous_subtypeVal⟩ (fun g x => eq g x) same
  · intro R _ _ _ μ
    exact StageLimit.charge_of_maps (Y := fun n => Y (a n)) (fun _ => isClosed_closure) hd hl μ
      (fun n => f (a n)) (fun n => hf (a n))

end Paper5.Insert
