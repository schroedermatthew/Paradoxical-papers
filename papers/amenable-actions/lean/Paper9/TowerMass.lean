import Paper9.TowerFrame
import Mathlib.Tactic.Linarith

/-! §7.2. Integrate a linear inequality in three clopen class
counts against any invariant probability of a finite tower. -/
open Set Filter Topology MeasureTheory
namespace Paper9.Tower
open Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    {R T : X → X → Prop} {A B C D : Set X}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

omit [TotallyDisconnectedSpace X] in
lemma Frame.mass (t : AFTower T) (hi : Invariant T μ) {x : X}
    (w : Frame T x) (d : IsClopen D) (st : Stable T D)
    (sub : D ⊆ sat T w.U) (a : w.respects A) :
    μ.real (D ∩ A) = qty T x A * μ.real (D ∩ w.U) := by
  classical
  let f (i : X) := w.h i '' (D ∩ w.U)
  have m : MeasurableSet (D ∩ w.U) := (d.inter w.cl).isOpen.measurableSet
  have s := (fin t x).inter_of_left A
  have e : D ∩ A = ⋃ i ∈ s.toFinset, f i := by
    ext y
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨hy,hy'⟩
      obtain ⟨z,hz,r⟩ := sub hy
      obtain ⟨i,hi,rfl⟩ := (w.coords z hz).2.2 (t.equiv.symm r)
      exact ⟨i,s.mem_toFinset.mpr ⟨hi,(a z hz i hi).mp hy'⟩,z,
        ⟨(st r).mp hy,hz⟩,rfl⟩
    · rintro ⟨i,hi,z,⟨hz,hz'⟩,rfl⟩
      obtain ⟨r,q⟩ := s.mem_toFinset.mp hi
      exact ⟨(st (w.mv _ r z)).mp hz,(a z hz' i r).mpr q⟩
  have dis : (s.toFinset : Set X).PairwiseDisjoint f := by
    intro i hi j hj ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,⟨_,u⟩,rfl⟩ ⟨z',⟨_,v⟩,eq⟩
    have r := (s.mem_toFinset.mp hi).1
    have q := (s.mem_toFinset.mp hj).1
    have p := w.mv _ q z'
    rw [eq] at p
    obtain rfl := w.sep _ u _ v (t.equiv.trans (w.mv _ r z) (t.equiv.symm p))
    exact ne ((w.coords _ u).2.1 r q eq.symm)
  have eq (i) (hi' : i ∈ s.toFinset) : μ.real (f i) = μ.real (D ∩ w.U) :=
    congrArg ENNReal.toReal (hi.image (w.mv _ (s.mem_toFinset.mp hi').1) m)
  rw [e,measureReal_biUnion_finset dis (fun i _ => (w.h i).measurableEmbedding.measurableSet_image' m),
    Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul,qty,ncard_eq_toFinset_card _ s]

lemma real_counts (t : AFTower T) (hi : Invariant T μ) (a : IsClopen A)
    (b : IsClopen B) (c : IsClopen C) (i j k : ℝ)
    (h : ∀ x, i * qty T x A + j * qty T x B + k * qty T x C ≤ 0) :
    i * μ.real A + j * μ.real B + k * μ.real C ≤ 0 := by
  classical
  choose w wa wb wc using fun x => frames t x a b c
  let U (x : X) := sat T (w x).U
  have cl (x) : IsClopen (U x) := sat_clopen t (w x).cl
  have st (x) : Stable T (U x) := Stable.sat t.equiv _
  let P (D : Set X) := i * μ.real (D ∩ A) + j * μ.real (D ∩ B) + k * μ.real (D ∩ C) ≤ 0
  have loc (x) (D : Set X) (d : IsClopen D) (l : Stable T D) (s : D ⊆ U x) : P D := by
    unfold P
    rw [(w x).mass t hi d l s (wa x),(w x).mass t hi d l s (wb x),
      (w x).mass t hi d l s (wc x),← mul_assoc,← mul_assoc,← mul_assoc,← add_mul,← add_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (h x) measureReal_nonneg
  have join (D E : Set X) (e : IsClopen E) (de : Disjoint D E) (p : P D) (q : P E) :
      P (D ∪ E) := by
    have split (H) (f : IsClopen H) :
        μ.real ((D ∪ E) ∩ H) = μ.real (D ∩ H) + μ.real (E ∩ H) := by
      rw [union_inter_distrib_right]
      exact measureReal_union (de.mono inter_subset_left inter_subset_left)
        (e.inter f).isOpen.measurableSet
    unfold P at *
    rw [split _ a,split _ b,split _ c]
    linarith only [p,q]
  have ind (s : Finset X) : ∀ D : Set X, IsClopen D → Stable T D →
      D ⊆ ⋃ x ∈ s, U x → P D := by
    induction s using Finset.induction_on with
    | empty =>
      intro D d _ sub
      have e : D = ∅ := subset_empty_iff.mp (by simpa using sub)
      simp [P,e]
    | @insert x s _ ih =>
      intro D d l sub
      have p := loc x (D ∩ U x) (d.inter (cl x)) (fun _ _ r => and_congr (l r) (st x r))
        inter_subset_right
      have q : P (D \ U x) := by
        apply ih _ (d.diff (cl x)) (fun _ _ r => and_congr (l r) (not_congr (st x r)))
        rintro y ⟨yD,ny⟩
        obtain ⟨z,hz,m⟩ := mem_iUnion₂.mp (sub yD)
        exact mem_iUnion₂.mpr ⟨z,(Finset.mem_insert.mp hz).resolve_left
          (fun e => ny (e ▸ m)),m⟩
      have dj : Disjoint (D ∩ U x) (D \ U x) := disjoint_left.mpr fun _ a b => b.2 a.2
      simpa only [inter_union_sdiff] using join _ _ (d.diff (cl x)) dj p q
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun x => (cl x).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,x,(w x).mem,t.equiv.refl x⟩)
  simpa only [P,univ_inter] using ind s univ isClopen_univ
    (fun _ _ _ => iff_of_true (mem_univ _) (mem_univ _)) hs

end Paper9.Tower
