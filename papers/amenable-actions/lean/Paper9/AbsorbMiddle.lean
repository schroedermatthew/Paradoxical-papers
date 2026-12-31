import Paper9.AbsorbSwap

/-! §6.3. Two homeomorphisms place the given copies of a compact
space in a common middle space. At each half step protect further
observations on one side and move the other side. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] {R : X → X → Prop}

lemma exhaustion_zero (h : IsAF R) :
    ∃ A : Exhaustion R, ∀ x y, A.T 0 x y → x = y := by
  obtain ⟨A⟩ := exhaustion h
  let T : ℕ → X → X → Prop := fun n => Nat.casesOn (motive := fun _ => X → X → Prop) n Eq A.T
  have t (n) : AFTower (T n) := by
    cases n with
    | zero =>
      exact ⟨⟨fun _ => rfl,Eq.symm,Eq.trans⟩,isClosed_eq continuous_fst continuous_snd,
        fun x y e => ⟨Homeomorph.refl _,e,fun _ => rfl⟩,
        fun _ => ⟨univ,isOpen_univ,mem_univ _,fun _ _ _ _ r => r⟩⟩
    | succ n => exact A.tower n
  have mono : ∀ ⦃m n⦄, m ≤ n → ∀ ⦃x y⦄, T m x y → T n x y := by
    intro m n le x y r
    cases m with
    | zero =>
      have e : x = y := r
      rw [e]
      exact (t n).equiv.refl _
    | succ m =>
      cases n with
      | zero => omega
      | succ n => exact A.mono (Nat.le_of_succ_le_succ le) r
  refine ⟨⟨T,t,mono,?_⟩,fun _ _ e => e⟩
  intro x y
  constructor
  · intro r
    obtain ⟨n,h⟩ := (A.union _ _).mp r
    exact ⟨n+1,h⟩
  · rintro ⟨n,r⟩
    exact A.sub n (mono (Nat.le_succ _) r)

variable {A : Exhaustion R} {J : Type}

structure Middle [CompactSpace X] (A : Exhaustion R) (x y : J → X) where
  a : X ≃ₜ X
  b : X ≃ₜ X
  ha : A.Bounded a
  hb : A.Bounded b
  k : ℕ
  P : Finset (Clopens X)
  align : ∀ i, (profile A k P).Same (a (x i)) (b (y i))

variable [CompactSpace X] {x y : J → X}

namespace Middle

def flip (s : Middle A x y) : Middle A y x :=
  ⟨s.b,s.a,s.hb,s.ha,s.k,s.P,fun i => (profile A s.k s.P).same_eqv.symm (s.align i)⟩

lemma start (x y : J → X) (h : ∀ u v, A.T 0 u v → u = v) : Nonempty (Middle A x y) := by
  let p := profile A 0 ∅
  have e (g) (hg : g ∈ p.F) (z) : g z = z := (h _ _ (p.move g hg z)).symm
  have b : A.Bounded (Homeomorph.refl X) := ⟨0,(A.tower 0).equiv.refl⟩
  refine ⟨Homeomorph.refl X,Homeomorph.refl X,b,b,0,∅,?_⟩
  intro j
  refine ⟨fun _ _ V v => (Finset.notMem_empty V v).elim,fun g hg f hf => ?_⟩
  rw [e _ hg,e _ hf,e _ hg,e _ hf]
  exact ⟨iff_of_true rfl rfl,fun i _ => iff_of_true ((A.tower i).equiv.refl _) ((A.tower i).equiv.refl _)⟩

structure Later (s t : Middle A x y) : Prop where
  le : s.k ≤ t.k
  sub : s.P ⊆ t.P
  left : ∀ V ∈ s.P, ∀ z, t.a z ∈ V ↔ s.a z ∈ V
  right : ∀ V ∈ s.P, ∀ z, t.b z ∈ V ↔ s.b z ∈ V
  first : ∀ n ≤ s.k, ∀ z w, A.T n (t.a z) (t.a w) ↔ A.T n (s.a z) (s.a w)
  second : ∀ n ≤ s.k, ∀ z w, A.T n (t.b z) (t.b w) ↔ A.T n (s.b z) (s.b w)

lemma Later.trans {s t u : Middle A x y} (h : Later s t) (g : Later t u) : Later s u :=
  ⟨h.le.trans g.le,h.sub.trans g.sub,
    fun V v z => (g.left V (h.sub v) z).trans (h.left V v z),
    fun V v z => (g.right V (h.sub v) z).trans (h.right V v z),
    fun i a z w => (g.first i (a.trans h.le) z w).trans (h.first i a z w),
    fun i a z w => (g.second i (a.trans h.le) z w).trans (h.second i a z w)⟩

lemma Later.flip {s t : Middle A x y} (h : Later s t) : Later s.flip t.flip :=
  ⟨h.le,h.sub,h.right,h.left,h.second,h.first⟩

lemma left_sparse (hr : MinimalAF R) (s : Middle A x y) (sp : Sparse R (range x)) :
    Sparse R (range (s.a ∘ x)) := by
  obtain ⟨n,m⟩ := s.ha
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ r
  have q := hr.eqv.trans (A.sub n (m (x i)))
    (hr.eqv.trans r (hr.eqv.symm (A.sub n (m (x j)))))
  exact congrArg s.a (sp (mem_range_self _) (mem_range_self _) q)

end Middle
end Paper9.Absorb
