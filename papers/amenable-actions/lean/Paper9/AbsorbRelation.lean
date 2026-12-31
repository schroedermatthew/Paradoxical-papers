import Paper9.AbsorbLabels
import Paper9.AbsorbKernel

/-! §6.1. The union of the kernels is minimal, sparse on the thin
set, and contains every original pair outside the saturation. -/

open Set Filter Topology
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] {R : X → X → Prop}

lemma hits_tower (A : Exhaustion R) (hr : MinimalAF R) {U : Set X}
    (o : IsOpen U) (ne : U.Nonempty) : ∃ n, ∀ z, z ∈ sat (A.T n) U := by
  have op (n) : IsOpen (sat (A.T n) U) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨y,hy,e⟩
    obtain ⟨g,rfl,m⟩ := (A.tower n).moves _ _ e
    exact mem_of_superset (g.continuous.continuousAt (o.mem_nhds hy))
      (fun z hz => ⟨_,hz,m z⟩)
  by_contra! h
  have d (n) : (sat (A.T (n+1)) U)ᶜ ⊆ (sat (A.T n) U)ᶜ := by
    apply compl_subset_compl.mpr
    rintro z ⟨y,hy,a⟩
    exact ⟨y,hy,A.mono (Nat.le_succ n) a⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (sat (A.T n) U)ᶜ) d h (op 0).isClosed_compl.isCompact
    (fun n => (op n).isClosed_compl)
  obtain ⟨y,r,hy⟩ := (hr.dense x).exists_mem_open o ne
  obtain ⟨n,e⟩ := (A.union x y).mp r
  exact mem_iInter.mp hx n ⟨y,hy,e⟩

namespace Labels
variable {A : Exhaustion R} {C : Set X} (D : Labels A C)

def S (x y : X) := ∃ i, D.q i x = D.q i y

omit [CompactSpace X] in
lemma sub {x y} (h : D.S x y) : R x y := by
  obtain ⟨i,h⟩ := h
  have e := (A.tower (D.k i)).equiv
  have m := D.move_q i x
  rw [h] at m
  exact A.sub _ (e.trans m (e.symm (D.move_q i y)))

omit [CompactSpace X] in
lemma sparse : Sparse D.S C := by
  rintro x hx y hy ⟨i,e⟩
  rwa [D.fixed i hx,D.fixed i hy] at e

lemma supported (hc : IsClosed C) : Supported R D.S C := by
  intro x y h n
  obtain ⟨i,e⟩ := (A.union _ _).mp h
  have a : A.T (D.k i) x y := A.mono (D.inc.id_le i) e
  have b := (A.tower (D.k i)).equiv.symm a
  have one {u v} (r : A.T (D.k i) u v) (ne : ¬ D.S u v) : u ∈ sat D.S C := by
    obtain ⟨j,le,t⟩ := ((eventually_ge_atTop i).and
      (around_finite hc (fin (A.tower (D.k i)) u))).exists
    have d : D.q (j+1) u ≠ D.q (j+1) v := fun g => ne ⟨j+1,g⟩
    have c := t _ (D.stay (le.trans (Nat.le_succ j)) r d) (D.close le r d)
    exact ⟨_,c,j+1,(D.fixed (j+1) c).symm⟩
  exact ⟨one a n,one b (fun ⟨j,p⟩ => n ⟨j,p.symm⟩)⟩

lemma sat_eq (hc : IsClosed C) : sat R C = sat D.S C := by
  apply Set.Subset.antisymm
  · rintro x ⟨y,hy,e⟩
    by_cases q : D.S x y
    · exact ⟨y,hy,q⟩
    · exact (D.supported hc e q).1
  · rintro x ⟨y,hy,e⟩
    exact ⟨y,hy,D.sub e⟩

lemma minimal [TotallyDisconnectedSpace X] (hr : MinimalAF R) : MinimalAF D.S := by
  constructor
  · exact ⟨fun i x y => D.q i x = D.q i y,
      fun i => kernel_tower (A.tower _) (D.cont_q i) (D.move_q i),
      fun i _ _ e => congrArg (D.f i) e,fun _ _ => Iff.rfl⟩
  intro x
  apply dense_iff_inter_open.mpr
  intro U ho ne
  obtain ⟨i,h⟩ := hits_tower A hr ho ne
  have t := (A.tower (D.k (i+1))).equiv
  have inc := D.inc (Nat.lt_succ_self i)
  obtain ⟨z,hz,large⟩ := (D.rule i x).large _ (A.mono inc.le (D.move_q i x))
  obtain ⟨y,hy,r⟩ := h z
  have zy := (A.tower (D.k i)).equiv.trans (A.mono (D.inc.id_le i) r) (D.move_q i y)
  exact ⟨y,hy,i+1,(large _ (t.trans hz (A.mono inc.le zy)) zy).symm⟩

end Labels
end Paper9.Absorb
