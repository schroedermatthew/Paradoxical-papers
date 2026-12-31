import Paper9.AbsorbShift

/-! §6.3. The shift on the exceptional set determines the relation
globally, since every additional pair has both ends in its saturation. -/

open Set
namespace Paper9.Absorb
variable {X : Type} {S R E : X → X → Prop} {K L : Set X}

lemma join_support (s : Supported E R K) (t : Supported R S L) :
    Supported E S (K ∪ L) := by
  have left : sat S L ⊆ sat S (K ∪ L) := by
    rintro x ⟨y,hy,h⟩
    exact ⟨y,Or.inr hy,h⟩
  have right : sat R K ⊆ sat S (K ∪ L) := by
    rintro x ⟨y,hy,h⟩
    by_cases h' : S x y
    · exact ⟨y,Or.inl hy,h'⟩
    · exact left (t h h').1
  intro x y h k
  by_cases g : R x y
  · exact ⟨left (t g k).1,left (t g k).2⟩
  · exact ⟨right (s h g).1,right (s h g).2⟩

lemma transfer {f : X → X} (he : Equivalence E) (hr : Equivalence R)
    (se : ∀ ⦃x y⦄, S x y → E x y) (sr : ∀ ⦃x y⦄, S x y → R x y)
    (ek : Supported E S K) (rl : Supported R S L)
    (ss : ∀ x y, S x y ↔ S (f x) (f y)) (map : f '' K = L)
    (onK : ∀ x ∈ K, ∀ y ∈ K, E x y ↔ R (f x) (f y)) (x y : X) :
    E x y ↔ R (f x) (f y) := by
  have back {z} (hz : f z ∈ sat S L) : z ∈ sat S K := by
    obtain ⟨u,hu,eq⟩ := hz
    rw [← map] at hu
    obtain ⟨v,hv,rfl⟩ := hu
    exact ⟨v,hv,(ss _ _).mpr eq⟩
  constructor
  · intro h
    by_cases s : S x y
    · exact sr ((ss _ _).mp s)
    obtain ⟨⟨a,ha,xa⟩,⟨b,hb,yb⟩⟩ := ek h s
    have e := he.trans (he.symm (se xa)) (he.trans h (se yb))
    exact hr.trans (sr ((ss _ _).mp xa))
      (hr.trans ((onK a ha b hb).mp e) (hr.symm (sr ((ss _ _).mp yb))))
  · intro h
    by_cases s : S (f x) (f y)
    · exact se ((ss _ _).mpr s)
    obtain ⟨ha,hb⟩ := rl h s
    obtain ⟨a,ak,xa⟩ := back ha
    obtain ⟨b,bk,yb⟩ := back hb
    have r := hr.trans (hr.symm (sr ((ss _ _).mp xa))) (hr.trans h (sr ((ss _ _).mp yb)))
    exact he.trans (se xa) (he.trans ((onK a ak b bk).mpr r) (he.symm (se yb)))

variable [TopologicalSpace X]

lemma realize_conjugate (f : X ≃ₜ X) (e : ∀ x y, E x y ↔ R (f x) (f y))
    (h : SingleHomeomorphism R) : SingleHomeomorphism E := by
  obtain ⟨T,hT⟩ := h
  refine ⟨MulAut.conj f⁻¹ T,fun x y => ?_⟩
  rw [e,hT]
  apply exists_congr
  intro n
  rw [← map_zpow,MulAut.conj_apply,inv_inv,Homeomorph.mul_apply,
    Homeomorph.mul_apply,Homeomorph.inv_apply,Homeomorph.symm_apply_eq]

def ThinCopy (X : Type) [TopologicalSpace X] [MeasurableSpace X] : Prop :=
  ∀ {R : X → X → Prop}, MinimalAF R → ∀ {Y : Set X}, IsClosed Y → Thin R Y →
    ∃ q : Bits → X, Continuous q ∧ Function.Injective q ∧
      (∀ u v, R (q u) (q v) ↔ E0 u v) ∧ (∀ u, q u ∉ sat R Y) ∧ Thin R (range q)

/-- Proposition 14. The two splitting operations and the sparse
extension turn the exceptional pairs into ordinary AF pairs. -/
theorem absorption [CompactSpace X] [T2Space X] [MeasurableSpace X]
    (split : Splitting X) (copy : ThinCopy X) (ext : SparseExtension X) (gps : Realization X)
    (hr : MinimalAF R) (he : Equivalence E) (sub : ∀ ⦃x y⦄, R x y → E x y)
    (hc : IsClosed K) (ht : Thin R K) (supp : Supported E R K)
    (emb : EmbedsE0 (fun u v : K => E u v)) : SingleHomeomorphism E := by
  obtain ⟨T,hT⟩ := split hr hc ht
  have st : Supported E T K := by
    intro x y h n
    by_cases e : R x y
    · exact hT.supported e n
    · rw [← hT.sat_eq]
      exact supp h e
  have tk : Thin T K := fun μ hp hi => ht μ hp ((hT.measures μ hp).mp hi)
  obtain ⟨q,cq,iq,rq,mq,tq⟩ := copy hT.af hc tk
  obtain ⟨d,td⟩ := make_copies emb cq iq rq mq tq
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨S,hS⟩ := split hT.af (isCompact_range d.cont).isClosed td
  have te : ∀ ⦃x y⦄, T x y → E x y := fun _ _ h => sub (hT.sub h)
  obtain ⟨H,ss,map,onK⟩ := d.extend ext hT.af hc hT.sparse te st hS
  have e := transfer he hT.af.eqv (fun _ _ h => te (hS.sub h)) hS.sub
    (join_support st hS.supported) hS.supported ss map onK
  exact realize_conjugate H e (gps hT.af.af hT.af.dense)

end Paper9.Absorb
