import Mathlib.Topology.Separation.DisjointCover
import Paper5.Tagged

/-! # Subdivision of rearrangements on a clopen set (§3.3)

The source is written in the subspace and the target is counted in the
ambient space. The same argument thus works in both directions, even when
the translate does not carry the entire subspace into itself.
-/

noncomputable section
open Classical TopologicalSpace Finset
namespace Paper5.AE

variable {Z G T S : Type} [TopologicalSpace Z] {A : Set Z} {m n : ℕ}

/-- The target equation excludes any image point outside A. -/
def Rearranges (A : Set Z) (r : T → A → Z) (m n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (P : J → Set A) (t : J → T),
    (∀ i, IsClopen (P i)) ∧ (∀ x, ∑ i, stack (P i) 1 x = m) ∧
      ∀ y, ∑ i, stack (r (t i) '' P i) 1 y = stack A n y

omit [TopologicalSpace Z] in
private theorem lands {J : Type} [Fintype J] {P : J → Set Z}
    (h : ∀ y, ∑ i, stack (P i) 1 y = stack A n y) (i : J) : P i ⊆ A := by
  intro y hy
  have le := single_le_sum (f := fun j => stack (P j) 1 y)
    (fun j _ => Nat.zero_le _) (mem_univ i)
  rw [h] at le
  by_contra bad
  simp [stack,hy,bad] at le

/-- Ambient stack equations and their restriction to the clopen source. -/
theorem ambient_iff [Group G] [MulAction G Z] [ContinuousConstSMul G Z]
    (hA : IsClopen A) :
    Moves G (stack A m) (stack A n) ↔ Rearranges A (fun (g : G) x => g • (x : Z)) m n := by
  constructor
  · rintro ⟨J,_,P,g,hp,hl,hr⟩
    refine ⟨J,inferInstance,fun i => Subtype.val ⁻¹' P i,g,
      fun i => (hp i).preimage continuous_subtypeVal,fun x => ?_,fun y => ?_⟩
    · simpa [stack,x.property] using hl x.val
    · have e (i : J) : (fun x : A => g i • (x : Z)) '' (Subtype.val ⁻¹' P i) =
          motion (g i) '' P i := by
        ext z
        exact ⟨fun ⟨x,hx,eq⟩ => ⟨x.val,hx,eq⟩,
          fun ⟨x,hx,eq⟩ => ⟨⟨x,lands hl i hx⟩,hx,eq⟩⟩
      simp_rw [e]
      exact hr y
  · rintro ⟨J,_,P,g,hp,hl,hr⟩
    refine ⟨J,inferInstance,fun i => Subtype.val '' P i,g,
      fun i => ⟨hA.1.isClosedMap_subtypeVal _ (hp i).1,hA.2.isOpenMap_subtypeVal _ (hp i).2⟩,
      fun x => ?_,fun y => ?_⟩
    · by_cases hx : x ∈ A
      · have e (i : J) : x ∈ Subtype.val '' P i ↔ (⟨x,hx⟩ : A) ∈ P i :=
          ⟨fun ⟨u,hu,e⟩ => (show u = ⟨x,hx⟩ from Subtype.ext e) ▸ hu,fun h => ⟨_,h,rfl⟩⟩
        simpa only [stack,e,ite_eq_left hx] using hl ⟨x,hx⟩
      · have miss (i : J) : x ∉ Subtype.val '' P i := by
          rintro ⟨u,_,rfl⟩
          exact hx u.property
        simp [stack,hx,miss]
    · simp_rw [Set.image_image]
      exact hr y

/-- Motions of the subspace give exactly whole-space equidecompositions. -/
theorem inner_iff [Group G] [MulAction G A] [ContinuousConstSMul G A] :
    Equidecomp G A m n ↔ Rearranges A (fun (g : G) x => ((g • x : A) : Z)) m n := by
  rw [equidecomp_iff]
  have e (g : G) (P : Set A) (x : A) :
      (x : Z) ∈ (fun u : A => ((g • u : A) : Z)) '' P ↔ x ∈ motion g '' P :=
    ⟨fun ⟨u,hu,h⟩ => ⟨u,hu,Subtype.ext h⟩,fun ⟨u,hu,h⟩ => ⟨u,hu,congrArg Subtype.val h⟩⟩
  constructor
  · rintro ⟨J,_,P,g,hp,hl,hr⟩
    refine ⟨J,inferInstance,P,g,hp,hl,fun y => ?_⟩
    by_cases hy : y ∈ A
    · have he (i : J) := e (g i) (P i) ⟨y,hy⟩
      simpa only [stack,he,ite_eq_left hy,height] using hr ⟨y,hy⟩
    · have miss (i : J) : y ∉ (fun u : A => ((g i • u : A) : Z)) '' P i := by
        rintro ⟨u,_,rfl⟩
        exact hy (g i • u).property
      simp [stack,hy,miss]
  · rintro ⟨J,_,P,g,hp,hl,hr⟩
    refine ⟨J,inferInstance,P,g,hp,hl,fun y => ?_⟩
    simpa only [stack,e,ite_eq_left y.property,height] using hr y.val

variable [CompactSpace A] [ZeroDimensionalSpace A]

/-- Compactness subdivides each piece into finitely many clopens on which
a single new label agrees with the original translation. -/
private theorem subdivide [Nonempty S] (r : A → Z) (ri : Function.Injective r)
    (s : S → A → Z) (P : Set A) (hp : IsClopen P)
    (agree : ∀ x ∈ P, ∃ (g : S) (U : Set A), IsClopen U ∧ x ∈ U ∧ ∀ y ∈ U, s g y = r y) :
    ∃ (l : ℕ) (D : Fin l → Set A) (g : Fin l → S), (∀ i, IsClopen (D i)) ∧
      (∀ x, ∑ i, stack (D i) 1 x = stack P 1 x) ∧
      ∀ y, ∑ i, stack (s (g i) '' D i) 1 y = stack (r '' P) 1 y := by
  have windows (x : A) : ∃ (g : S) (U : Set A), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, y ∈ P → s g y = r y := by
    by_cases hx : x ∈ P
    · obtain ⟨g,U,hU,hu,e⟩ := agree x hx
      exact ⟨g,U,hU.2,hu,fun y hy _ => e y hy⟩
    · exact ⟨Classical.arbitrary S,Pᶜ,hp.1.isOpen_compl,hx,fun _ h h' => (h h').elim⟩
  choose t U ho hu eq using windows
  have cover : ⋃ x, U x = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,hu x⟩
  obtain ⟨l,C,hC,hcov,hd⟩ :=
    (IsOpenCover.of_sets ho cover).exists_finite_nonempty_disjoint_clopen_cover
  choose a ha using fun i => (hC i).2
  let D (i : Fin l) := P ∩ (C i : Set A)
  have uniq (x : A) (hx : x ∈ P) : ∃! i, x ∈ D i := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ x))
    exact ⟨i,⟨hx,hi⟩,fun j hj => by_contra fun ne =>
      Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd ne)) hj.2 hi⟩
  have im (i : Fin l) : s (t (a i)) '' D i = r '' D i :=
    Set.EqOn.image_eq fun y hy => eq (a i) y (ha i hy.2) hy.1
  refine ⟨l,D,fun i => t (a i),fun i => hp.inter (C i).isClopen,
    fun x => count_split D x P (fun _ h => h.1) (uniq x),fun y => ?_⟩
  simp_rw [im]
  apply count_split
  · exact fun _ ⟨x,hx,e⟩ => ⟨x,hx.1,e⟩
  rintro ⟨x,hx,rfl⟩
  simpa only [ri.mem_set_image] using uniq x hx

/-- Replace the motions piece by piece without changing either multiplicity. -/
theorem Rearranges.change [Nonempty S] {r : T → A → Z} {s : S → A → Z}
    (h : Rearranges A r m n) (inj : ∀ t, Function.Injective (r t))
    (agree : ∀ t x, r t x ∈ A →
      ∃ (g : S) (U : Set A), IsClopen U ∧ x ∈ U ∧ ∀ y ∈ U, s g y = r t y) :
    Rearranges A s m n := by
  obtain ⟨J,_,P,t,hp,hl,hr⟩ := h
  choose l D g hd hs ht using fun i => subdivide (r (t i)) (inj _) s (P i) (hp i)
    (fun x hx => agree _ x (lands hr i ⟨x,hx,rfl⟩))
  refine ⟨Σ i, Fin (l i),inferInstance,fun p => D p.1 p.2,fun p => g p.1 p.2,
    fun p => hd _ _,fun x => ?_,fun y => ?_⟩
  · rw [Fintype.sum_sigma]
    exact (sum_congr rfl fun i _ => hs i x).trans (hl x)
  · rw [Fintype.sum_sigma]
    exact (sum_congr rfl fun i _ => ht i y).trans (hr y)

end Paper5.AE
