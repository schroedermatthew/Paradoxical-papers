import Paper9.OrbitGCard
import Paper9.GermUnion

/-! Successive uniform approximations using the lifted
quotient towers. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.OrbitG

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {D N : Subgroup G} {R F : X → X → Prop}


def Approx (X : Type) [TopologicalSpace X] [MulAction G X] (D N : Subgroup G) :=
  ∀ (I : Finset G), (∀ g ∈ I, g ∈ D) → ∀ n : ℕ, 0 < n →
    ∃ F : X → X → Prop, Control D N F ∧ (∀ x y, Orb N x y → F x y) ∧ Uniform F I n

structure Chain (G : Type) [Group G] where
  D : ℕ → Subgroup G
  N : ℕ → Subgroup G
  d0 : D 0 = ⊥
  n0 : N 0 = ⊥
  dm : Monotone D
  nm : Monotone N
  finite : ∀ n, (N n : Set G).Finite
  normal : ∀ n, NormalIn (D n) (N n)
  exhaust : ∀ g, ∃ n, g ∈ D n

structure Plan (X : Type) [TopologicalSpace X] [MulAction G X] (p : Chain G) where
  T : ℕ → X → X → Prop
  controlled : ∀ n, Control (p.D n) (p.N n) (T n)
  inc : ∀ n, T n ≤ T (n+1)
  approx : ∀ I : Finset G, ∀ k : ℕ, ∃ n ≥ k, (∀ g ∈ I, g ∈ p.D n) ∧ Uniform (T n) I n

variable [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X]
  [ContinuousConstSMul G X] {D₀ N₀ : Subgroup G}

theorem step (c : Control D₀ N₀ R) (le : D₀ ≤ D) (ln : N₀ ≤ N) (hn : NormalIn D N)
    (h : Approx X D N) (I : Finset G) (hi : ∀ g ∈ I, g ∈ D) (n : ℕ) (pos : 0 < n) :
    ∃ S, Control D N S ∧ R ≤ S ∧ Uniform S I n := by
  classical
  obtain ⟨J,hj,bound⟩ := c.bound
  have sub : ∀ g ∈ I ∪ J, g ∈ D := fun g hg =>
    (Finset.mem_union.mp hg).elim (hi _) (fun a => le (hj _ a))
  obtain ⟨F,p,nf,u⟩ := h (I ∪ J) sub (rate n J.card) (rate_pos pos)
  obtain ⟨s,sel,_⟩ := lemma30a c.tame (Embed.digits X)
  obtain ⟨new',extends'⟩ := lemma30b c p le ln hn nf sel
  refine ⟨pull s F,new',extends',?_⟩
  intro x g hg
  have small (g) (h : g ∈ (I : Set G) ∪ (J : Set G)) :=
    u (s x) g (Finset.mem_union.mpr h)
  apply compare pos (p.tame.fin (s x)) (new'.tame.fin x) _ _ small g hg
  · intro y hy no
    obtain ⟨j,hj,e⟩ := bound y _ (sel.inside y)
    refine ⟨j,hj,?_⟩
    rw [e]
    exact no
  · intro y hy no
    obtain ⟨j,hj,e⟩ := bound _ y (c.eqv.symm (sel.inside y))
    exact ⟨j,hj,s y,hy,e⟩

theorem plan [Countable G] (p : Chain G) (h : ∀ i, Approx X (p.D (i+1)) (p.N (i+1))) :
    Nonempty (Plan X p) := by
  classical
  obtain ⟨f,e⟩ := (countable_univ (α := G)).exists_eq_range univ_nonempty
  let I (n : ℕ) := ((Finset.range n).image f).filter fun g => g ∈ p.D n
  have sub (n) : ∀ g ∈ I n, g ∈ p.D n := fun _ hg => (Finset.mem_filter.mp hg).2
  let K (n) := {R : X → X → Prop // Control (p.D n) (p.N n) R}
  have base : Control (p.D 0) (p.N 0) (Eq : X → X → Prop) := by
    rw [p.d0,p.n0]; exact diagonal G X
  have exists_next (n : ℕ) (R : K n) :
      ∃ S : K (n+1), R.val ≤ S.val ∧ Uniform S.val (I (n+1)) (n+1) := by
    obtain ⟨S,c,l,u⟩ := step R.property (p.dm (Nat.le_succ _)) (p.nm (Nat.le_succ _))
      (p.normal _) (h n) _ (sub _) _ (Nat.succ_pos _)
    exact ⟨⟨S,c⟩,l,u⟩
  choose next hn using exists_next
  let S : ∀ n, K n := Nat.rec (motive := K) ⟨Eq,base⟩ next
  refine ⟨⟨fun n => (S n).val,fun n => (S n).property,fun n => (hn n (S n)).1,?_⟩⟩
  intro L k
  have ev : ∀ᶠ i in atTop, ∀ g ∈ L, g ∈ I (i+1) := by
    refine L.eventually_all.mpr fun g _ => ?_
    obtain ⟨a,ha⟩ := p.exhaust g
    obtain ⟨b,rfl⟩ := (show g ∈ range f by rw [← e]; exact mem_univ _)
    filter_upwards [eventually_ge_atTop a,eventually_ge_atTop b] with i ia ib
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ib)),p.dm (Nat.le_succ_of_le ia) ha⟩
  obtain ⟨i,hi,ik⟩ := (ev.and (eventually_ge_atTop k)).exists
  exact ⟨i+1,Nat.le_succ_of_le ik,fun g hg => sub _ _ (hi g hg),
    fun x g hg => (hn i (S i)).2 x g (hi g hg)⟩

end Paper9.OrbitG
