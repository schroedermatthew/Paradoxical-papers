import Paper9.AFSplice

/-! In an arbitrary neighborhood of one point, three disjoint
transversals to a sufficiently high tower are available. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.AF

variable {X : Type} [TopologicalSpace X] {R : X → X → Prop} {A B C U : Set X}


structure Base (R : X → X → Prop) where
  rel : ℕ → X → X → Prop
  t : ∀ n, AFTower (rel n)
  mono : ∀ {n m}, n ≤ m → ∀ x y, rel n x y → rel m x y
  union : ∀ x y, R x y ↔ ∃ n, rel n x y
  dense : ∀ x, Dense {y | R x y}

theorem base (ha : IsAF R) (hd : ∀ x, Dense {y | R x y}) : Nonempty (Base R) := by
  obtain ⟨r,t,inc,h⟩ := ha
  refine ⟨⟨r,t,?_,h,hd⟩⟩
  intro n m le x y xy
  induction le with
  | refl => exact xy
  | step _ ih => exact inc _ _ _ ih

theorem Base.eqv (b : Base R) : Equivalence R := by
  refine ⟨fun x => (b.union _ _).mpr ⟨0,(b.t 0).equiv.refl x⟩,?_,?_⟩
  · intro x y r
    obtain ⟨i,h⟩ := (b.union _ _).mp r
    exact (b.union _ _).mpr ⟨i,(b.t i).equiv.symm h⟩
  · intro x y z r s
    obtain ⟨i,h⟩ := (b.union _ _).mp r
    obtain ⟨j,g⟩ := (b.union _ _).mp s
    exact (b.union _ _).mpr ⟨max i j,(b.t _).equiv.trans (b.mono (le_max_left _ _) _ _ h)
      (b.mono (le_max_right _ _) _ _ g)⟩

theorem Base.hit [CompactSpace X] (b : Base R) (o : IsOpen U) (ne : U.Nonempty) :
    ∃ n, ∀ m ≥ n, Hits (b.rel m) U := by
  let F (n : ℕ) := sat (b.rel n) U
  have mono : Monotone F := by
    rintro n m le x ⟨y,hy,r⟩
    exact ⟨y,hy,b.mono le _ _ r⟩
  have c : univ ⊆ ⋃ n, F n := by
    intro x _
    obtain ⟨y,r,h⟩ := (b.dense x).exists_mem_open o ne
    obtain ⟨n,k⟩ := (b.union _ _).mp r
    exact mem_iUnion.mpr ⟨n,y,h,k⟩
  obtain ⟨n,hn⟩ := isCompact_univ.elim_directed_cover F
    (fun n => sat_open (b.t n) o) c mono.directed_le
  exact ⟨n,fun _ le x => mono le (hn (mem_univ x))⟩

variable [T2Space X] [ZeroDimensionalSpace X] [PerfectSpace X]

theorem split {q : X} (hu : IsClopen U) (hq : q ∈ U) :
    ∃ V W, IsClopen V ∧ IsClopen W ∧ q ∈ V ∧ W.Nonempty ∧ V ⊆ U ∧ W ⊆ U ∧ Disjoint V W := by
  have h : U \ {q} ∈ 𝓝[≠] q :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hu.2.mem_nhds hq)) self_mem_nhdsWithin
  obtain ⟨y,hy,ne⟩ := Filter.nonempty_of_mem h
  obtain ⟨W,hw,yw,sub⟩ := exists_isClopen_mem_of_isOpen (hu.2.sdiff isClosed_singleton) ⟨hy,ne⟩
  exact ⟨U \ W,W,hu.diff hw,hw,⟨hq,fun hq' => (sub hq').2 rfl⟩,⟨y,yw⟩,sdiff_subset,
    fun _ h => (sub h).1,disjoint_left.mpr fun _ h => h.2⟩

variable [CompactSpace X]

theorem Base.three (b : Base R) {q : X} (ho : IsOpen U) (hq : q ∈ U) (k : ℕ) :
    ∃ m ≥ k, ∃ A B C, Mark (b.rel m) A ∧ Mark (b.rel m) B ∧ Mark (b.rel m) C ∧ q ∈ A ∧
      A ⊆ U ∧ B ⊆ U ∧ C ⊆ U ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
  obtain ⟨V,hv,qv,vu⟩ := exists_isClopen_mem_of_isOpen ho hq
  obtain ⟨P,L,hp,hl,qp,ln,pv,lv,d⟩ := split hv qv
  obtain ⟨W,K,hw,hk,qw,kn,wp,kp,d'⟩ := split hp qp
  obtain ⟨i,hi⟩ := b.hit hw.2 ⟨q,qw⟩
  obtain ⟨j,hj⟩ := b.hit hk.2 kn
  obtain ⟨l,hl'⟩ := b.hit hl.2 ln
  let m := max (max k i) (max j l)
  obtain ⟨S,hs,thin,qs,sw⟩ := small (b.t m) hw.2 qw
  obtain ⟨A,a,aw,sa⟩ := mark (b.t m) hw (hi m (le_max_of_le_left (le_max_right _ _))) hs thin sw
  obtain ⟨B,g,bk⟩ := select (b.t m) hk (hj m (le_max_of_le_right (le_max_left _ _)))
  obtain ⟨C,c,cl⟩ := select (b.t m) hl (hl' m (le_max_of_le_right (le_max_right _ _)))
  exact ⟨m,le_max_of_le_left (le_max_left _ _),A,B,C,a,g,c,sa qs,
    aw.trans (wp.trans (pv.trans vu)),bk.trans (kp.trans (pv.trans vu)),cl.trans (lv.trans vu),
    d'.mono aw bk,d.mono (aw.trans wp) cl,d.mono (bk.trans kp) cl⟩

end Paper9.AF
