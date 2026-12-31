import Paper9.TowerScore

/-! Section 7.2. Eliminate the current positive integer level
except for a clopen remainder of arbitrarily small mass. -/
open Set MeasureTheory Topology Filter
open scoped Classical
namespace Paper9.Tower
open Absorb
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] {A B D P E : Set X}

namespace Columns
variable {d : Columns G X} {N H k : ℕ} {δ η : ℝ}

variable [MeasurableSpace X] {v : Test G X}

lemma after_merge (z : Level v d N H (k+1) δ) (le : k ≤ N)
    (src : E ⊆ side v d (fun s => s = ↑(k+1 : ℕ)))
    (q : ∀ x, qty d.T x P = quota k (d.score v.A v.B x))
    (m : d.Merge E P) (x) (hx : x ∈ m.result.base) :
    -(N : ℤ) ≤ m.result.score v.A v.B x ∧
      m.result.score v.A v.B x ≤ N ∧
      ((k : ℤ) < m.result.score v.A v.B x → (k : ℤ) < d.score v.A v.B x) := by
  have a (i) (hi : i ∈ m.parts x) :
      d.score v.A v.B i = ↑(k+1 : ℕ) := (src (m.src x hx i hi)).2
  have cap := m.cap x hx
  rw [q] at cap
  have h := z.bound x
  rw [m.score_eq x hx,Finset.sum_congr rfl a,Finset.sum_const,nsmul_eq_mul]
  by_cases p : d.score v.A v.B x < 0
  · have u := (quota_bounds k p).2
    have t := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr cap)
      (show (0 : ℤ) ≤ ↑(k+1 : ℕ) by omega)
    have l : (0 : ℤ) ≤ ((m.parts x).card : ℤ) * (↑(k+1 : ℕ) : ℤ) := by positivity
    rw [mul_comm] at t
    omega
  rw [quota_zero _ (not_lt.mp p)] at cap
  rw [Nat.eq_zero_of_le_zero cap,Nat.cast_zero,zero_mul,add_zero]
  exact ⟨h.1,h.2,fun e => e⟩

variable [CompactSpace X] [TotallyDisconnectedSpace X] [ContinuousConstSMul G X]
    [Nonempty X]

variable [Countable G] [BorelSpace X] [PerfectSpace X]

omit [Nonempty X] in
lemma trim (hm : MulAction.IsMinimal G X) (cmp : Strict G X)
    (a : IsClopen A) (b : IsClopen B) (p : 0 < η)
    (le : ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
      μ.real A ≤ μ.real B) :
    ∃ E, IsClopen E ∧ E ⊆ A ∧ Small G (A \ E) η ∧ Cut.Fits G E B 1 1 := by
  by_cases ne : A.Nonempty
  · obtain ⟨Q,c,s,h⟩ := tiny hm a ne p
    have eq : A \ (A \ Q) = Q := by ext x; simp only [Set.mem_sdiff]; exact
      ⟨fun k => by by_contra n; exact k.2 ⟨k.1,n⟩,fun k => ⟨s k,fun n => n.2 k⟩⟩
    refine ⟨A \ Q,a.diff c,sdiff_subset,?_,cmp _ _ (a.diff c) b ?_⟩
    · rw [eq]
      exact fun μ i j => (h μ i j).2
    intro μ i j
    have u := measureReal_union (μ := μ)
      (show Disjoint (A \ Q) Q from disjoint_left.mpr fun _ y => y.2) c.isOpen.measurableSet
    rw [sdiff_union_of_subset s] at u
    linarith only [u,le μ i j,(h μ i j).1]
  have e := not_nonempty_iff_eq_empty.mp ne
  subst A
  exact ⟨∅,isClopen_empty,empty_subset _,fun μ _ _ => by simpa using p.le,
    ⟨fun _ _ => (1,0),fun _ => .const _,fun _ _ a => a.elim,fun _ _ _ _ a => a.elim⟩⟩

lemma drop_level (hm : MulAction.IsMinimal G X) (cmp : Strict G X)
    (z : Level v d N H (k+1) δ) (le : k ≤ N) (p : 0 < η) :
    ∃ u : Columns G X, d.T ≤ u.T ∧ Level v u N ((N+1)*H) k (δ+η) := by
  let F := side v d (fun s => s = ↑(k+1 : ℕ))
  obtain ⟨P,c,q⟩ := d.slots v.a v.b k
  obtain ⟨E,e,sub,l,⟨f⟩⟩ := trim hm cmp (show IsClopen F from side_cl _ _ _) c p
    (fun _ _ _ => room v d c q)
  have safe (x) (hx : x ∈ P) : d.b.r x ∉ E := by
    intro m
    have a : d.score v.A v.B (d.b.r x) = ↑(k+1 : ℕ) := (sub m).2
    have pos : 0 < qty d.T x P := (ncard_pos ((fin d.t.tower x).inter_of_left _)).mpr
      ⟨x,d.t.tower.equiv.refl x,hx⟩
    rw [q,d.score_same (d.b.move x),a,quota_zero _ (by omega)] at pos
    omega
  obtain ⟨m⟩ := d.merge e (fun _ h => (sub h).1) safe f
  refine ⟨m.result,m.le,m.height_le z.height ?_,?_,?_⟩
  · intro x
    rw [q]
    have w := (z.bound x).1
    exact (quota_le _ _).trans (by omega)
  · intro x
    rw [m.result.score_same (m.result.b.move x)]
    have h := after_merge z le sub q m _ (m.result.root x)
    exact ⟨h.1,h.2.1⟩
  intro μ hp hi
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (z.small μ hp hi) (l μ hp hi)))
  rintro x ⟨b,u⟩
  have m' : x ∈ d.base \ E := m.base ▸ b
  have h := (after_merge z le sub q m _ b).2.2 u
  by_cases a : ↑(k+1 : ℕ) < d.score v.A v.B x
  · exact Or.inl ⟨m'.1,a⟩
  exact Or.inr ⟨⟨m'.1,by change d.score v.A v.B x = ↑(k+1 : ℕ); omega⟩,m'.2⟩

end Columns
end Paper9.Tower
