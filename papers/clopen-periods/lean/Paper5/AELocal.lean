import Mathlib.Topology.ClopenBox
import Mathlib.Topology.Separation.DisjointCover
import Paper5.Pieces
import Paper2.FiniteAvoidance

/-!
# The group of piecewise translations on a clopen set (§3.3)

A translation of a small clopen can be realized on that clopen by a
homeomorphism of the whole set. At a fixed point the construction uses
two exchanges through another point in its orbit.
-/

noncomputable section
open Classical TopologicalSpace

namespace Paper5.AE

variable {G Z : Type*} [Group G] [TopologicalSpace Z] [MulAction G Z] {A : Set Z}

/-- §3.3. Homeomorphisms that agree locally on clopens with group elements. -/
def fullGroup (G : Type*) [Group G] [MulAction G Z] (A : Set Z) : Subgroup (A ≃ₜ A) where
  carrier := {f | ∀ x : A, ∃ (g : G) (U : Set A), IsClopen U ∧ x ∈ U ∧
    ∀ y ∈ U, (f y : Z) = g • (y : Z)}
  one_mem' := fun x => ⟨1, Set.univ, isClopen_univ, Set.mem_univ x, fun y _ => (one_smul G y.val).symm⟩
  mul_mem' := by
    intro f h hf hh x
    obtain ⟨a,U,hu,hx,ha⟩ := hh x
    obtain ⟨b,V,hv,hy,hb⟩ := hf (h x)
    refine ⟨b * a, U ∩ h ⁻¹' V, hu.inter (hv.preimage h.continuous), ⟨hx,hy⟩, ?_⟩
    intro y hm
    rw [Homeomorph.mul_apply, hb _ hm.2, ha _ hm.1, mul_smul]
  inv_mem' := by
    intro f hf x
    obtain ⟨g,U,hu,hx,hg⟩ := hf (f.symm x)
    refine ⟨g⁻¹, f.symm ⁻¹' U, hu.preimage f.symm.continuous, hx, ?_⟩
    intro y hy
    have eq := hg (f.symm y) hy
    rw [f.apply_symm_apply] at eq
    change (f.symm y : Z) = _
    exact (inv_smul_smul g _).symm.trans (congrArg (g⁻¹ • ·) eq.symm)

instance continuous_fullGroup : ContinuousConstSMul (fullGroup G A) A :=
  ⟨fun f => f.val.continuous⟩

theorem local_translate (f : fullGroup G A) (x : A) :
    ∃ (g : G) (U : Set A), IsClopen U ∧ x ∈ U ∧
      ∀ y ∈ U, ((f • y : A) : Z) = g • (y : Z) :=
  f.property x

section Countable
variable [CompactSpace A] [T2Space Z] [ZeroDimensionalSpace Z]

/-- §3.3. Local agreement is equivalent to agreement on a finite clopen partition. -/
theorem mem_fullGroup_iff (f : A ≃ₜ A) :
    f ∈ fullGroup G A ↔
      ∃ (n : ℕ) (U : Fin n → Clopens A) (g : Fin n → G),
        (∀ i, U i ≠ ⊥) ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧
        (∀ x : A, ∃ i, x ∈ U i) ∧ ∀ i, ∀ y ∈ U i, (f y : Z) = g i • (y : Z) := by
  constructor
  · intro hf
    choose g V hc hx ht using (local_translate (G := G) ⟨f,hf⟩)
    have cover : ⋃ x, V x = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,hx x⟩
    obtain ⟨n,U,hu,he,hd⟩ :=
      (IsOpenCover.of_sets (fun x => (hc x).2) cover).exists_finite_nonempty_disjoint_clopen_cover
    choose a ha using fun i => (hu i).2
    exact ⟨n,U,fun i => g (a i),fun i => (hu i).1,hd,
      fun x => Set.mem_iUnion.mp (he (Set.mem_univ x)),
      fun i y hy => ht _ _ (ha i hy)⟩
  · rintro ⟨n,U,g,_,_,hc,ht⟩ x
    obtain ⟨i,hi⟩ := hc x
    exact ⟨g i,U i,(U i).isClopen,hi,ht i⟩

/-- §3.3. A finite list of clopens and translations determines the homeomorphism. -/
instance countable_fullGroup [Countable G] [SecondCountableTopology Z] :
    Countable (fullGroup G A) := by
  let Code := Σ n : ℕ, (Fin n → Clopens A) × (Fin n → G)
  have : Countable (Clopens A) := Clopens.countable_iff_secondCountable.mpr inferInstance
  have rep (f : fullGroup G A) : ∃ c : Code,
      (∀ x : A, ∃ i : Fin c.1, x ∈ c.2.1 i) ∧
      ∀ i, ∀ y ∈ c.2.1 i, ((f • y : A) : Z) = c.2.2 i • (y : Z) := by
    obtain ⟨n,U,g,_,_,hc,ht⟩ := (mem_fullGroup_iff (G := G) f.val).mp f.property
    exact ⟨⟨n,U,g⟩,hc,ht⟩
  choose code hcode using rep
  have inj : Function.Injective code := by
    intro f g he
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    have hf := (hcode f).2
    rw [he] at hf
    obtain ⟨i,hi⟩ := (hcode g).1 x
    exact (hf i x hi).trans ((hcode g).2 i x hi).symm
  exact inj.countable

end Countable

open Paper2.Graph.Named
variable [ContinuousConstSMul G Z]

/-- §3.3. Exchange a clopen and its disjoint translate and fix the complement. -/
theorem exchange_translate (g : G) (U : Set Z) (hu : IsClopen U)
    (ha : U ⊆ A) (hg : motion g '' U ⊆ A) (hd : Disjoint U (motion g '' U)) :
    ∃ f : fullGroup G A, ∀ x : A, (x : Z) ∈ U → ((f • x : A) : Z) = g • (x : Z) := by
  let V := motion g '' U
  have hv : IsClopen V := clopen_move hu _
  let e : U ≃ₜ V := (motion g).image U
  let s := swapMap hu hv hd e
  have left (x : Z) (hx : x ∈ U) : s x = g • x :=
    from_left e ⟨x,hx⟩
  have right (x : Z) (hx : x ∈ V) : s x = g⁻¹ • x :=
    from_right hd e ⟨x,hx⟩
  have fixed (x : Z) (hx : x ∈ (U ∪ V)ᶜ) : s x = x := by
    change exchange e x = x
    have hl : x ∉ U := fun h => hx (.inl h)
    have hr : x ∉ V := fun h => hx (.inr h)
    simp [exchange,hl,hr]
  have stay (x : Z) (hx : x ∈ A) : s x ∈ A := by
    by_cases h : x ∈ U
    · rw [left x h]
      exact hg ⟨x,h,rfl⟩
    by_cases j : x ∈ V
    · rw [right x j]
      exact ha (e.symm ⟨x,j⟩).property
    rwa [fixed x (by simp [h,j])]
  have stable (x : Z) : x ∈ A ↔ s x ∈ A :=
    ⟨stay x, fun hx => (exchange_invol hd e x) ▸ stay (s x) hx⟩
  let f : A ≃ₜ A := s.subtype (p := fun z => z ∈ A) (q := fun z => z ∈ A) stable
  have hf : f ∈ fullGroup G A := by
    intro x
    by_cases h : x.val ∈ U
    · exact ⟨g, Subtype.val ⁻¹' U, hu.preimage continuous_subtypeVal, h, fun y => left y⟩
    by_cases j : x.val ∈ V
    · exact ⟨g⁻¹, Subtype.val ⁻¹' V, hv.preimage continuous_subtypeVal, j, fun y => right y⟩
    refine ⟨1, Subtype.val ⁻¹' (U ∪ V)ᶜ, (hu.union hv).compl.preimage continuous_subtypeVal,
      show x.val ∈ (U ∪ V)ᶜ from by simp [h,j], ?_⟩
    intro y hy
    exact (fixed y hy).trans (one_smul G y.val).symm
  exact ⟨⟨f,hf⟩,fun x => left x⟩

variable [T2Space Z] [ZeroDimensionalSpace Z]

/-- §3.3. At a point moved by the translation, one exchange suffices. -/
theorem extension_of_ne (hA : IsClopen A) (x : A) (g : G)
    (hx : g • (x : Z) ∈ A) (hne : g • (x : Z) ≠ (x : Z)) :
    ∃ (f : fullGroup G A) (U : Set A), IsClopen U ∧ x ∈ U ∧
      ∀ y ∈ U, ((f • y : A) : Z) = g • (y : Z) := by
  obtain ⟨P,Q,hp,hq,hxp,hxq,hd⟩ := t2_separation hne.symm
  obtain ⟨U,hu,hxu,hs⟩ := exists_isClopen_mem_of_isOpen
    ((hp.inter hA.2).inter ((hq.inter hA.2).preimage (motion g).continuous))
    (show (x : Z) ∈ (P ∩ A) ∩ (motion g ⁻¹' (Q ∩ A)) from ⟨⟨hxp,x.property⟩,hxq,hx⟩)
  have tgt : motion g '' U ⊆ Q ∩ A := Set.image_subset_iff.mpr fun _ hy => (hs hy).2
  obtain ⟨f,hf⟩ := exchange_translate g U hu (fun _ hy => (hs hy).1.2)
    (fun _ hy => (tgt hy).2) (hd.mono (fun _ hy => (hs hy).1.1) (fun _ hy => (tgt hy).1))
  exact ⟨f,Subtype.val ⁻¹' U,hu.preimage continuous_subtypeVal,hxu,hf⟩

/-- §3.3. At a fixed point go first to a different point of the same orbit
in A, then use the other translation to come back. -/
theorem local_extension (hA : IsClopen A)
    (moves : ∀ x : A, ∃ h : G, h • (x : Z) ∈ A ∧ h • (x : Z) ≠ (x : Z))
    (x : A) (g : G) (hx : g • (x : Z) ∈ A) :
    ∃ (f : fullGroup G A) (U : Set A), IsClopen U ∧ x ∈ U ∧
      ∀ y ∈ U, ((f • y : A) : Z) = g • (y : Z) := by
  by_cases hg : g • (x : Z) = (x : Z)
  · obtain ⟨h,hy,hn⟩ := moves x
    obtain ⟨e,U,hu,hxu,he⟩ := extension_of_ne hA x h hy hn
    have back : (g * h⁻¹) • ((e • x : A) : Z) = (x : Z) := by
      rw [he x hxu, mul_smul, inv_smul_smul, hg]
    obtain ⟨f,V,hv,hxv,hf⟩ := extension_of_ne hA (e • x) (g * h⁻¹)
      (back.symm ▸ x.property) (by rw [back,he x hxu]; exact hn.symm)
    refine ⟨f * e,U ∩ (motion e ⁻¹' V),hu.inter (hv.preimage (motion e).continuous),
      ⟨hxu,hxv⟩,?_⟩
    intro z hz
    rw [mul_smul, hf (e • z) hz.2, he z hz.1, mul_smul, inv_smul_smul]
  · exact extension_of_ne hA x g hx hg

end Paper5.AE
