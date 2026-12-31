import Paper6.MarkPlace

/-! # Continuous equivariant choices of marks, (17) of §6.3 -/

noncomputable section
namespace Paper6
open Classical Finset Filter Topology Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [MulAction Γ B] {S : Finset Γ} {D : Proper S}
  {J : ℕ → Shape Γ} {E : ℕ → Set B} {P : B → Set (Mark Γ)} {n m i : ℕ}

theorem descendants_shift (J : ℕ → Shape Γ)
    (ep : ∀ (g : Γ) b x j, (x,j) ∈ P (g • b) ↔ (g⁻¹*x,j) ∈ P b)
    (g : Γ) (b : B) (x : Γ) (j : ℕ) :
    x ∈ descendants J (P (g • b)) j ↔ g⁻¹*x ∈ descendants J (P b) j := by
  have f (u : Γ) (c : B) (v : Γ) (hv : v ∈ descendants J (P (u • c)) j) :
      u⁻¹*v ∈ descendants J (P c) j := by
    obtain ⟨⟨a,r⟩,ha,he⟩ := hv
    refine ⟨(u⁻¹*a,r),(ep _ _ _ _).mp ha,?_⟩
    rcases branch_mem.mp he with ⟨rfl,rfl⟩|⟨t,ht,rfl⟩
    · exact mem_insert_self _ _
    exact branch_mem.mpr (.inr ⟨_,ht,mul_assoc _ _ _⟩)
  exact ⟨f g b x,fun h => by simpa using f g⁻¹ (g • b) (g⁻¹*x) (by simpa)⟩

variable [TopologicalSpace B]

omit [MulAction Γ B] in
theorem descendants_clopen (hr : Geometry D J n)
    (hp : ∀ b, ∀ p ∈ P b, p.2 < n) (cp : ∀ p, IsClopen {b | p ∈ P b})
    (j : ℕ) (v : Γ) : IsClopen {b | v ∈ descendants J (P b) j} := by
  let r := (range n).sup fun t => (J t).diam
  have bound (b : B) (p : Mark Γ) (h : p ∈ P b) (e : (v,j) ∈ branch J p.2 p.1) :
      D.d p.1 v ≤ r := by
    obtain ⟨le,sub⟩ := hr.branch (hp b p h) e
    exact (hr.rad (hp b p h) (sub (hr.center (le.trans_lt (hp b p h)) v))).trans
      (le_sup (f := fun t => (J t).diam) (mem_range.mpr (hp b p h)))
  apply test_clopen
  intro b
  filter_upwards [near_eq D cp b v r n] with c eq
  constructor
  · rintro ⟨p,h,e⟩
    exact ⟨p,(eq p (hp c p h) (bound c p h e)).mp h,e⟩
  · rintro ⟨p,h,e⟩
    exact ⟨p,(eq p (hp b p h) (bound b p h e)).mpr h,e⟩

omit [MulAction Γ B] in
theorem fresh_test (hr : Geometry D J n)
    (hp : ∀ b, ∀ p ∈ P b, p.2 < n) (cp : ∀ p, IsClopen {b | p ∈ P b})
    (i : ℕ) (v : Γ) : IsClopen {b | v ∈ fresh D J (P b) i} := by
  have eq : {b | v ∈ fresh D J (P b) i} =
      (⋃ g ∈ {g | D.d v g ≤ (J i).R}, {b | g ∈ descendants J (P b) i})ᶜ := by
    ext b
    simp only [Set.mem_ofPred_eq,fresh_iff,Set.mem_compl_iff,Set.mem_iUnion]
    apply not_congr
    exact ⟨fun ⟨g,h,d⟩ => ⟨g,d,h⟩,fun ⟨g,d,h⟩ => ⟨g,h,d⟩⟩
  rw [eq]
  exact ((D.finite v (J i).R).isClopen_biUnion fun g _ =>
    descendants_clopen hr hp cp i g).compl

variable [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B] [ContinuousConstSMul Γ B]

/-- (17). Use the proper coloring and its greedy passes on the free base,
at descending scales. Marks above the stage are empty. -/
theorem marks17 (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J n)
    (hL : ListData D J E n) (he : ∀ j < n, IsClopen (E j)) :
    ∃ M : B → ℕ → Set Γ,
      (∀ b, (∀ i < n, M b i ⊆ sites Γ E b i) ∧ Nested J (M b) n ∧
        Separated D J (M b) n ∧ Covers D J (M b) (sites Γ E b) n) ∧
      (∀ (g : Γ) b i v, v ∈ M (g • b) i ↔ g⁻¹*v ∈ M b i) ∧
      (∀ i v, IsClopen {b | v ∈ M b i}) ∧ (∀ b i, n ≤ i → M b i = ∅) := by
  have build (t : ℕ) (ht : t ≤ n) :
      ∃ P : B → Set (Mark Γ), (∀ b, Centers D J E b (P b) n t) ∧
        (∀ p, IsClopen {b | p ∈ P b}) ∧
        ∀ (g : Γ) b x j, (x,j) ∈ P (g • b) ↔ (g⁻¹*x,j) ∈ P b := by
    induction ht using Nat.decreasingInduction with
    | self =>
      exact ⟨fun _ => ∅,fun _ => ⟨by simp,by simp,fun i le lt => by omega⟩,
        fun _ => isClopen_empty,by simp⟩
    | of_succ i hi ih =>
      obtain ⟨P,hp,cp,ep⟩ := ih
      have bound := fun b p h => ((hp b).valid p h).2.1
      obtain ⟨N,sub,cn,en,sep,cov⟩ := separated_fresh D hf (J i).R
        (fun b => sites Γ E b i ∩ fresh D J (P b) i)
        (fun v => (site_test (he i hi) v).inter (fresh_test hr bound cp i v))
        (fun g b x => and_congr (sites_shift g b i x) (move_fresh D J ep i g b x))
      refine ⟨fun b => P b ∪ {p | p.2 = i ∧ p.1 ∈ N b},
        fun b => (hp b).add hr hL hi (sub b) (sep b) (cov b),?_,?_⟩
      · intro p
        by_cases e : p.2 = i
        · simpa [e,Set.ofPred_or] using (cp p).union (cn p.1)
        simpa [e] using cp p
      exact fun g b x j => or_congr (ep g b x j) (and_congr Iff.rfl (en g b x))
  obtain ⟨P,hp,cp,ep⟩ := build 0 (Nat.zero_le _)
  refine ⟨fun b => descendants J (P b),fun b => (hp b).complete hr hL,
    fun g b i v => descendants_shift J ep g b v i,
    descendants_clopen hr (fun b p h => ((hp b).valid p h).2.1) cp,?_⟩
  intro b i le
  apply Set.eq_empty_of_forall_notMem
  rintro v ⟨p,h,e⟩
  have lt := ((hp b).valid p h).2.1
  exact (not_lt_of_ge le) ((hr.branch lt e).1.trans_lt lt)

end Paper6
