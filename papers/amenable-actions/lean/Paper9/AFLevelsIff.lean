import Paper9.AFLevels
import Paper9.GermRestrictions

/-! In the reverse direction, the clopen levels separate each
class. The local homeomorphisms between levels extend to ambient
moves by the chart swap. Local separation forces uniqueness
of the resulting germs, including under inclusions of towers. -/

open Set TopologicalSpace Filter Topology
namespace Paper9
variable {X : Type} [TopologicalSpace X] {R S : X → X → Prop}

namespace AF.Levels
variable (p : Levels R)

lemma index {a b : p.A} {i j : p.I} {x : X}
    (hi : i ∈ p.rows a) (hj : j ∈ p.rows b)
    (hx : x ∈ p.w a i '' p.base a) (hy : x ∈ p.w b j '' p.base b) :
    a = b ∧ i = j :=
  Prod.mk.inj ((p.partition x).unique (y₁ := (a,i)) (y₂ := (b,j)) ⟨hi,hx⟩ ⟨hj,hy⟩)

include p

lemma equiv : Equivalence R := by
  constructor
  · intro x
    obtain ⟨⟨a,i⟩,⟨hi,z,hz,e⟩,_⟩ := p.partition x
    exact (p.classes x x).mpr ⟨a,z,hz,i,hi,i,hi,e,e⟩
  · intro x y h
    obtain ⟨a,t,ht,i,hi,j,hj,u,v⟩ := (p.classes x y).mp h
    exact (p.classes y x).mpr ⟨a,t,ht,j,hj,i,hi,v,u⟩
  · intro x y z h k
    obtain ⟨a,t,ht,i,hi,j,hj,u,v⟩ := (p.classes x y).mp h
    obtain ⟨b,s,hs,l,hl,m,hm,v',w⟩ := (p.classes y z).mp k
    obtain ⟨rfl,rfl⟩ := p.index hj hl ⟨t,ht,v⟩ ⟨s,hs,v'⟩
    have ts := (p.w a j).injective (v.trans v'.symm)
    subst s
    exact (p.classes x z).mpr ⟨a,t,ht,i,hi,m,hm,u,w⟩

lemma sep (x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ z ∈ U, R y z → y = z := by
  obtain ⟨⟨a,i⟩,⟨hi,hx⟩,_⟩ := p.partition x
  refine ⟨p.w a i '' p.base a,(p.level_clopen a i hi).2,hx,?_⟩
  intro y hy z hz e
  obtain ⟨b,t,ht,j,hj,l,hl,v,w⟩ := (p.classes y z).mp e
  have ji := (p.index hj hi ⟨t,ht,v⟩ hy).2
  have li := (p.index hl hi ⟨t,ht,w⟩ hz).2
  subst j l
  exact v.symm.trans w

lemma charts : Germ.T3 R := by
  intro x y h
  obtain ⟨a,z,hz,i,hi,j,hj,rfl,rfl⟩ := (p.classes x y).mp h
  let V := p.w a i '' p.base a
  let g := (p.w a i).symm.trans (p.w a j)
  have e (t) : g (p.w a i t) = p.w a j t := by
    simp only [g,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  refine ⟨g.toOpenPartialHomeomorph.restrOpen V (p.level_clopen a i hi).2,
    ⟨mem_univ _,mem_image_of_mem _ hz⟩,e z,?_⟩
  intro u hu
  obtain ⟨t,ht,rfl⟩ := hu.2
  exact (p.classes _ _).mpr ⟨a,t,ht,i,hi,j,hj,rfl,(e t).symm⟩

lemma closed [T2Space X] [CompactSpace X] : IsClosed {u : X × X | R u.1 u.2} := by
  let : Finite p.A := p.finiteBases
  let : Finite p.I := p.finiteRows
  let graph (a : p.A) (i j : p.I) := (fun t => (p.w a i t,p.w a j t)) '' p.base a
  have eq : {u : X × X | R u.1 u.2} =
      ⋃ a, ⋃ i ∈ p.rows a, ⋃ j ∈ p.rows a, graph a i j := by
    ext ⟨x,y⟩
    simp only [mem_ofPred_eq,p.classes,mem_iUnion]
    constructor
    · rintro ⟨a,t,ht,i,hi,j,hj,v,w⟩
      exact ⟨a,i,hi,j,hj,t,ht,Prod.ext v w⟩
    rintro ⟨a,i,hi,j,hj,t,ht,e⟩
    exact ⟨a,t,ht,i,hi,j,hj,congrArg Prod.fst e,congrArg Prod.snd e⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun a =>
    (p.rows a).toFinite.isClosed_biUnion fun i _ =>
      (p.rows a).toFinite.isClosed_biUnion fun j _ =>
        ((p.clopen a).1.isCompact.image
          ((p.w a i).continuous.prodMk (p.w a j).continuous)).isClosed

theorem tower [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X] : AFTower R :=
  ⟨p.equiv,p.closed,p.charts.move p.equiv,p.sep⟩

end AF.Levels

theorem aftower_iff_levels [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X] :
    AFTower R ↔ Nonempty (AF.Levels R) := ⟨AFTower.levels,fun ⟨p⟩ => p.tower⟩

/-- Local charts of a subtower and a larger tower giving the same
pair agree on a neighborhood of the source. -/
theorem AFTower.compatible (t : AFTower R) (sub : S ≤ R) {x : X} {f g : X → X}
    (cf : ContinuousAt f x) (cg : ContinuousAt g x)
    (hf : ∀ᶠ z in 𝓝 x, S z (f z)) (hg : ∀ᶠ z in 𝓝 x, R z (g z))
    (e : f x = g x) : f =ᶠ[𝓝 x] g := by
  obtain ⟨U,o,h,sep⟩ := t.separated (f x)
  filter_upwards [cf (o.mem_nhds h),cg (o.mem_nhds (show g x ∈ U from e ▸ h)),hf,hg]
    with z a b m n
  exact sep _ a _ b (t.equiv.trans (t.equiv.symm (sub z _ m)) n)

end Paper9
