import Paper9.GermInput
import Paper9.GermSwap

/-! §4.2. Open partial representatives of (G1) and (G2) and the
ambient atlases used in Lemma 6 describe the same germs. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {r : X → X → Prop} {E : Tame X}

/-- A representative for each prescribed germ, with (G1) and (G2). -/
structure PartialGerms (r : X → X → Prop) where
  chart : ∀ x y, r x y → OpenPartialHomeomorph X X
  domain : ∀ x y h, x ∈ (chart x y h).source
  maps : ∀ x y h, chart x y h x = y
  compose : ∀ x y z h k p, ∀ᶠ u in 𝓝 x,
    chart y z k (chart x y h u) = chart x z p u
  stable : ∀ x y h, ∀ᶠ u in 𝓝 x, ∃ k : r u (chart x y h u),
    ∀ᶠ v in 𝓝 u, chart x y h v = chart u (chart x y h u) k v

namespace PartialGerms
variable (P : PartialGerms r)

def allows (f : H X) (x : X) := ∃ y, ∃ h : r x y, ∀ᶠ u in 𝓝 x, f u = P.chart x y h u

lemma at_source {f : H X} {x y : X} {h : r x y}
    (e : ∀ᶠ u in 𝓝 x, f u = P.chart x y h u) : f x = y :=
  e.self_of_nhds.trans (P.maps x y h)

lemma diagonal {x : X} (h : r x x) : ∀ᶠ u in 𝓝 x, P.chart x x h u = u := by
  let f := P.chart x x h
  have a := f.open_source.mem_nhds (P.domain x x h)
  have b : f.source ∈ 𝓝 (f x) := by rw [show f x = x from P.maps _ _ h]; exact a
  filter_upwards [a,f.continuousAt (P.domain x x h) b,P.compose x x x h h h] with u m n e
  exact f.injOn n m e

lemma local_rule {f : H X} {x : X} (e : P.allows f x) :
    ∀ᶠ u in 𝓝 x, P.allows f u := by
  obtain ⟨y,h,t⟩ := e
  filter_upwards [eventually_eventually_nhds.mpr t,P.stable x y h] with u a b
  obtain ⟨k,q⟩ := b
  exact ⟨_,k,(a.and q).mono fun _ v => v.1.trans v.2⟩

lemma inverse (e : Equivalence r) {f : H X} {x : X} (a : P.allows f x) :
    P.allows f.symm (f x) := by
  obtain ⟨y,h,t⟩ := a
  have fy := P.at_source t
  rw [fy]
  refine ⟨x,e.symm h,?_⟩
  have p : ∀ᶠ u in 𝓝 x, P.chart y x (e.symm h) (f u) = u := by
    filter_upwards [t,P.compose x y x h (e.symm h) (e.refl x),P.diagonal (e.refl x)] with u b c d
    rw [b,c,d]
  have q : ∀ᶠ u in 𝓝 (f.symm y), P.chart y x (e.symm h) (f u) = u := by
    rw [show f.symm y = x from (congrArg f.symm fy.symm).trans (f.symm_apply_apply x)]
    exact p
  filter_upwards [f.symm.continuous.continuousAt.eventually q] with u a
  rwa [f.apply_symm_apply,eq_comm] at a

lemma composable (e : Equivalence r) {f g : H X} {x : X} (a : P.allows f x)
    (b : P.allows g (f x)) : P.allows (f.trans g) x := by
  obtain ⟨y,h,t⟩ := a
  have fy := P.at_source t
  subst y
  obtain ⟨z,k,w⟩ := b
  refine ⟨z,e.trans h k,?_⟩
  filter_upwards [t,f.continuous.continuousAt.eventually w,
    P.compose x (f x) z h k (e.trans h k)] with u a b c
  exact b.trans (by rw [a]; exact c)

lemma realizes [T2Space X] [LocallyCompactSpace X] [ZeroDimensionalSpace X]
    (x y : X) (h : r x y) : ∃ f : H X, P.allows f x ∧ f x = y := by
  by_cases e : x = y
  · subst y
    exact ⟨Homeomorph.refl X,⟨x,h,(P.diagonal h).mono fun _ a => a.symm⟩,rfl⟩
  have n : x ≠ P.chart x y h x := by rwa [P.maps]
  have t : Equivalence (fun _ _ : X => True) :=
    ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
  obtain ⟨f,b,a,_⟩ := T3.swap_germ t (P.chart x y h) (P.domain x y h) n (fun _ _ => trivial)
  exact ⟨f,⟨y,h,a⟩,b.trans (P.maps _ _ h)⟩

lemma link [T2Space X] [LocallyCompactSpace X] [ZeroDimensionalSpace X]
    (x y : X) : Link P.allows x y ↔ r x y := by
  refine ⟨?_,P.realizes x y⟩
  rintro ⟨f,⟨z,h,b⟩,rfl⟩
  rwa [P.at_source b]

/-- A prescribed system on a closed subrelation is admissible as
an input to the ambient version of the common system lemma. -/
def atlas [T2Space X] [LocallyCompactSpace X] [ZeroDimensionalSpace X]
    (e : Equivalence r) (c : IsClosed {p : X × X | r p.1 p.2}) (sub : r ≤ E.r) :
    Atlas E univ where
  has := P.allows
  ends := fun {f x} h => ⟨mem_univ _,mem_univ _,sub _ _ ((P.link _ _).mp ⟨f,h,rfl⟩)⟩
  refl := fun {x} _ => ⟨x,e.refl x,(P.diagonal (e.refl x)).mono fun _ a => a.symm⟩
  inv := P.inverse e
  comp := P.composable e
  stable := P.local_rule
  germ := by
    rintro f g x ⟨y,h,a⟩ b
    exact ⟨y,h,(a.and b).mono fun _ t => t.2.symm.trans t.1⟩
  unique := by
    rintro f g x ⟨y,h,a⟩ ⟨z,k,b⟩ q
    have yz := (P.at_source a).symm.trans (q.trans (P.at_source b))
    subst z
    exact (a.and b).mono fun _ t => t.1.trans t.2.symm
  closed := by simp only [P.link]; exact c

end PartialGerms

/-- Conversely, choose a chart through each pair reached by the atlas.
Composition and stability follow from uniqueness on a neighborhood. -/
theorem Atlas.representatives (A : Atlas E univ) :
    ∃ P : PartialGerms A.rel, ∀ f x, P.allows f x ↔ A.has f x := by
  have get (x y : X) (h : A.rel x y) : ∃ f : H X, A.has f x ∧ f x = y := h
  choose b a m using get
  let P : PartialGerms A.rel := {
    chart x y h := (b x y h).toOpenPartialHomeomorph
    domain _ _ _ := mem_univ _
    maps := m
    compose := by
      intro x y z h k p
      have s : A.has (b y z k) (b x y h x) := by rw [m]; exact a _ _ k
      exact A.unique (A.comp (a x y h) s) (a x z p) (by simp [m])
    stable := by
      intro x y h
      filter_upwards [A.stable (a x y h)] with u hu
      let k : A.rel u (b x y h u) := ⟨_,hu,rfl⟩
      exact ⟨k,A.unique hu (a _ _ k) (m _ _ k).symm⟩
  }
  refine ⟨P,fun f x => ⟨?_,?_⟩⟩
  · rintro ⟨y,h,t⟩
    exact A.germ (a _ _ h) (EventuallyEq.symm t)
  · intro h
    let k : A.rel x (f x) := ⟨_,h,rfl⟩
    exact ⟨_,k,A.unique h (a _ _ k) (m _ _ k).symm⟩

/-- Lemma 6 for the printed input, a finite family of prescribed
partial germs on closed subrelations. The conclusions include the
conjugating maps and a countable cover by global charts. -/
theorem lemma6_partial [T2Space X] [LocallyCompactSpace X] [ZeroDimensionalSpace X]
    [SecondCountableTopology X] (h : TameInput r) {I : Type} [Finite I]
    (R : I → X → X → Prop) (e : ∀ i, Equivalence (R i))
    (c : ∀ i, IsClosed {p : X × X | R i p.1 p.2}) (sub : ∀ i, R i ≤ r)
    (P : ∀ i, PartialGerms (R i)) :
    ∃ T : Atlas h.tame univ, T.Full ∧
      (∀ i, ∃ b : H X, (∀ x, r x (b x)) ∧
        ∀ f x, (P i).allows f (b x) → T.has (adjust b f) x) ∧
      ∃ D : Set (H X), D.Countable ∧ (∀ f ∈ D, ∀ x, T.has f x) ∧
        ∀ x y, r x y → ∃ f ∈ D, f x = y := by
  let A (i : I) : Atlas h.tame univ := (P i).atlas (e i) (c i) (sub i)
  obtain ⟨T,t,b⟩ := lemma6 h A
  refine ⟨T,t,?_,chart_cover t⟩
  intro i
  obtain ⟨u,m,_,p⟩ := b i
  exact ⟨u,m,fun _ _ => p⟩

end Paper9.Germ
