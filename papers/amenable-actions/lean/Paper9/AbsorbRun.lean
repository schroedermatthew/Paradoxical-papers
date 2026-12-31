import Paper9.AbsorbMiddle

/-! §6.3. Alternate the two sides. Each clopen test and every
finite tower are eventually protected on both sides. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] {R : X → X → Prop}
    {A : Exhaustion R} {J : Type} {x y : J → X}

namespace Middle

def Protect (s : Middle A x y) (n : ℕ) (V : Clopens X) : Prop :=
  (∃ U ∈ s.P, ∀ z, s.a z ∈ U ↔ z ∈ V) ∧
    ∀ z w, A.T n z w → A.T s.k (s.a z) (s.a w)

lemma Protect.later {s t : Middle A x y} {n V} (p : Protect s n V) (h : Later s t) :
    Protect t n V := by
  obtain ⟨U,v,e⟩ := p.1
  exact ⟨⟨U,h.sub v,fun z => (h.left _ v _).trans (e z)⟩,fun _ _ r =>
    A.mono h.le ((h.first _ le_rfl _ _).mpr (p.2 _ _ r))⟩

structure Path (A : Exhaustion R) (x y : J → X) where
  s : ℕ → Middle A x y
  later : ∀ i j, i ≤ j → Later (s i) (s j)
  test : ∀ n (V : Clopens X), ∃ i, Protect (s i) n V ∧ Protect (s i).flip n V

def Path.flip (r : Path A x y) : Path A y x :=
  ⟨fun i => (r.s i).flip,fun _ _ le => (r.later _ _ le).flip,fun n V => by
    obtain ⟨i,p,q⟩ := r.test n V
    exact ⟨i,q,p⟩⟩

variable [PerfectSpace X] [Nonempty X] [TotallyDisconnectedSpace X]
    [TopologicalSpace J] [CompactSpace J]

lemma advance (hr : MinimalAF R) (s : Middle A x y) (cx : Continuous x)
    (cy : Continuous y) (iy : Function.Injective y) (sy : Sparse R (range y))
    (n : ℕ) (V : Clopens X) : ∃ t : Middle A x y, Later s t ∧ Protect t n V := by
  classical
  obtain ⟨l,ml⟩ := s.ha
  let k := max s.k (max n l)
  let U : Clopens X := ⟨s.a.symm ⁻¹' V,V.isClopen.preimage s.a.symm.continuous⟩
  let P := insert U s.P
  let p := profile A s.k s.P
  let q := profile A k P
  obtain ⟨f,m,D,c,le,mv,cl,sub,sp,align,agree⟩ := match_open A hr s.k p.pattern q.pattern
    (s.b.continuous.comp cy) (s.a.continuous.comp cx) (s.b.injective.comp iy)
    (s.flip.left_sparse hr sy) (fun i => p.same_eqv.symm (s.align i))
  let packet : Packet p := ⟨m,le,D,cl,sp,f,c,mv,align⟩
  obtain ⟨u,h,act⟩ := packet.swap
  have a (i : J) : q.Same (s.a (x i)) ((s.b.trans u) (y i)) := by
    rw [Homeomorph.trans_apply,act (s.b (y i)) (sub (mem_range_self i))]
    exact q.same_eqv.symm (agree i)
  let t : Middle A x y := ⟨s.a,s.b.trans u,s.ha,s.hb.trans h.bounded,k,P,a⟩
  refine ⟨t,⟨le_max_left _ _,Finset.subset_insert _ _,fun _ _ _ => Iff.rfl,
    fun W w z => h.sets W w (s.b z),fun _ _ _ _ => Iff.rfl,
    fun i hi z w => h.old i hi _ _⟩,⟨U,Finset.mem_insert_self _ _,?_⟩,?_⟩
  · intro z
    change s.a.symm (s.a z) ∈ V ↔ z ∈ V
    rw [s.a.symm_apply_apply]
  · intro z w r
    have a : l ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    have b : n ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    let e := (A.tower k).equiv
    exact e.trans (e.symm (A.mono a (ml z))) (e.trans (A.mono b r) (A.mono a (ml w)))

lemma path (hr : MinimalAF R) (zero : ∀ u v, A.T 0 u v → u = v)
    (cx : Continuous x) (cy : Continuous y) (ix : Function.Injective x)
    (iy : Function.Injective y) (sx : Sparse R (range x)) (sy : Sparse R (range y)) :
    Nonempty (Path A x y) := by
  let : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  obtain ⟨p,hp⟩ := (countable_univ (α := ℕ × Clopens X)).exists_eq_range univ_nonempty
  have step (i : ℕ) (s : Middle A x y) : ∃ t, Later s t ∧
      Protect t (p i).1 (p i).2 ∧ Protect t.flip (p i).1 (p i).2 := by
    obtain ⟨v,a,c⟩ := advance hr s cx cy iy sy (p i).1 (p i).2
    obtain ⟨w,b,d⟩ := advance hr v.flip cy cx ix sx (p i).1 (p i).2
    exact ⟨w.flip,a.trans b.flip,c.later b.flip,d⟩
  choose f hf using step
  obtain ⟨u⟩ := start x y zero
  let s := Nat.rec (motive := fun _ => Middle A x y) u f
  refine ⟨s,?_,?_⟩
  · intro i j le
    induction le with
    | refl =>
      exact ⟨le_rfl,Finset.Subset.refl _,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,
        fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
    | @step j _ ih => exact ih.trans (hf j (s j)).1
  · intro n V
    have mem : (n,V) ∈ range p := by rw [← hp]; exact mem_univ _
    obtain ⟨i,hi⟩ := mem
    exact ⟨i+1,by simpa only [hi] using! (hf i (s i)).2⟩

end Middle
end Paper9.Absorb
