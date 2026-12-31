import Paper9.CutLength
import Paper9.CutLift

/-! §3.1. Transfer a word bound through the symbolic model.
Every active label already occurs in the original packing, by
density and local constancy. Replace inactive labels by the identity. -/

open Set TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut

variable {G X : Type} [Group G] [MulAction G X] {C : Set X → Prop}
    {A B : Set X} {S : Set G} {n L : ℕ}

theorem short_labels {Z : Type} [TopologicalSpace Z] [MulAction G Z]
    {U V : Set Z} (u : IsClopen U)
    (r : Packing G U V (Fin (n+1)) (Fin n))
    (label : ∀ i z, z ∈ U → (r.step i z).1 ∈ S) :
    Short G S 1 U V (n+1) n := by
  let step (i) (z) := (if z ∈ U then (r.step i z).1 else 1,(r.step i z).2)
  have active (i) (z) (h : z ∈ U) : step i z = r.step i z := by
    unfold step
    rw [ite_eq_left h]
  refine ⟨⟨step,?_,?_,?_⟩,?_⟩
  · intro i
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    filter_upwards [(test u).eventually_eq z,(r.lc i).eventually_eq z] with y e f
    unfold step
    rw [e,f]
  · intro i z hz
    rw [active _ _ hz]
    exact r.into i z hz
  · intro i j z w hz hw
    rw [active _ _ hz,active _ _ hw]
    exact r.inj i j z w hz hw
  · intro i z
    change Words S 1 (step i z).1
    by_cases h : z ∈ U
    · rw [active _ _ h]
      exact .letter (label i z h)
    simpa only [step,h,ite_false] using (Words.one (S := S) 1)

variable [Countable G]

theorem short_transfer_all (h : Law G C) (a : C A) (b : C B) (S : Set G) (n L : ℕ)
    (p : Chart G C A B (Fin (n+1)) (Fin n))
    (letters : ∀ i x, x ∈ A → (p.step i x).1 ∈ S)
    (bound : ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z] [ZeroDimensionalSpace Z]
      [MulAction G Z] [ContinuousConstSMul G Z], ∀ U V : Set Z, IsClopen U → IsClopen V →
        Short G S 1 U V (n+1) n → Short G S L U V 1 1) :
    ∃ q : Chart G C A B (Fin 1) (Fin 1), ∀ i x, Words S L (q.step i x).1 := by
  obtain ⟨Z,_,_,_,_,_,⟨f⟩⟩ := symbolic h (p.read_code h a b)
  obtain ⟨U,V,u,v,src,tgt,r,eq⟩ := p.lift f
  have label (i z) (hz : z ∈ U) : (r.step i z).1 ∈ S := by
    let W := U ∩ {y | r.step i y = r.step i z}
    have o : IsOpen W := u.2.inter ((r.lc i).isClopen_fiber _).2
    obtain ⟨x,m⟩ := f.dense.exists_mem_open o ⟨z,hz,rfl⟩
    have e : r.step i z = p.step i x := m.2.symm.trans (eq i x)
    rw [e]
    exact letters i x ((src x).mp m.1)
  obtain ⟨s,w⟩ := bound Z U V u v (short_labels u r label)
  obtain ⟨q,e⟩ := f.pull_chart src tgt s
  exact ⟨q,fun i x => by rw [e]; exact w _ _⟩

theorem short_transfer (h : Law G C) (a : C A) (b : C B) (S : Set G) (n L : ℕ)
    (p : Chart G C A B (Fin (n+1)) (Fin n))
    (letters : ∀ i x, x ∈ A → (p.step i x).1 ∈ S)
    (bound : ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z] [ZeroDimensionalSpace Z]
      [MulAction G Z] [ContinuousConstSMul G Z], ∀ U V : Set Z, IsClopen U → IsClopen V →
        Short G S 1 U V (n+1) n → Short G S L U V 1 1) :
    ∃ q : Chart G C A B (Fin 1) (Fin 1), ∀ i x, x ∈ A → Words S L (q.step i x).1 := by
  obtain ⟨q,hq⟩ := short_transfer_all h a b S n L p letters bound
  exact ⟨q,fun i x _ => hq i x⟩

end Paper9.Cut
