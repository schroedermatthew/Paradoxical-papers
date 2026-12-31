import Paper6.Gcd

/-! # Deleting and combining rows (§§7.2, 7.5)
A projection remembers the common coordinates and its selected single rows.
The data below specify the kernels, without postulating any maps between factors. -/

namespace Paper6
open Set Function Topology

structure Diagram (Y : Type) [TopologicalSpace Y]
    (X : Rows → Type) [∀ I, TopologicalSpace (X I)] where
  q : ∀ I, C(Y, X I)
  onto : ∀ I, Surjective (q I)
  ker : ∀ I y z, q I y = q I z ↔
    q ∅ y = q ∅ z ∧ ∀ k ∈ I, q {k} y = q {k} z

namespace Diagram
variable {Y : Type} [TopologicalSpace Y] {X : Rows → Type}
  [∀ I, TopologicalSpace (X I)] (P : Diagram Y X) {I J : Rows}

theorem smaller (h : J ⊆ I) {y z : Y} (e : P.q I y = P.q I z) :
    P.q J y = P.q J z := by
  obtain ⟨b,r⟩ := (P.ker _ _ _).mp e
  exact (P.ker _ _ _).mpr ⟨b,fun k hk => r k (h hk)⟩

variable [CompactSpace Y] [∀ I, T2Space (X I)]

theorem quotient (I : Rows) : IsQuotientMap (P.q I) :=
  (P.q I).continuous.isClosedMap.isQuotientMap (P.q I).continuous (P.onto I)

noncomputable def drop (h : J ⊆ I) : C(X I, X J) :=
  (P.quotient I).lift (P.q J) (fun _ _ => P.smaller h)

@[simp] theorem drop_q (h : J ⊆ I) (y : Y) : P.drop h (P.q I y) = P.q J y :=
  DFunLike.congr_fun (IsQuotientMap.lift_comp (P.quotient I) (P.q J)
    (fun _ _ => P.smaller h)) y

theorem drop_onto (h : J ⊆ I) : Surjective (P.drop h) := by
  intro x
  obtain ⟨y,rfl⟩ := P.onto J x
  exact ⟨_,P.drop_q h y⟩

theorem drop_equivariant {Γ : Type} [Group Γ] [MulAction Γ Y]
    [∀ K, MulAction Γ (X K)] (he : ∀ K (g : Γ) y, P.q K (g • y) = g • P.q K y)
    (h : J ⊆ I) (g : Γ) (x : X I) : P.drop h (g • x) = g • P.drop h x := by
  obtain ⟨y,rfl⟩ := P.onto I x
  rw [← he, P.drop_q, P.drop_q, he]

/-- Rowwise independence, stated on the full configurations. -/
def CanSplice : Prop :=
  ∀ (I : Rows) (y z : Y), P.q ∅ y = P.q ∅ z →
    ∃ t, P.q ∅ t = P.q ∅ y ∧ (∀ k ∈ I, P.q {k} t = P.q {k} y) ∧
      ∀ k ∉ I, P.q {k} t = P.q {k} z

noncomputable abbrev Fiber (I J : Rows) :=
  {a : X I × X J // P.drop (inter_subset_left : I ∩ J ⊆ I) a.1 =
    P.drop (inter_subset_right : I ∩ J ⊆ J) a.2}

noncomputable def split (I J : Rows) : C(X (I ∪ J), P.Fiber I J) := by
  let l := P.drop (subset_union_left : I ⊆ I ∪ J)
  let r := P.drop (subset_union_right : J ⊆ I ∪ J)
  have agree : ∀ x, P.drop (inter_subset_left : I ∩ J ⊆ I) (l x) =
      P.drop (inter_subset_right : I ∩ J ⊆ J) (r x) := by
    intro x
    obtain ⟨y, rfl⟩ := P.onto _ x
    simp only [l, r, drop_q]
  exact ⟨fun x => ⟨(l x, r x), agree x⟩, (l.continuous.prodMk r.continuous).subtype_mk
    (fun x => agree x)⟩

/-- §7.2, Theorem B(d). A compatible pair has exactly one amalgamation. -/
theorem split_bijective (hs : P.CanSplice) (I J : Rows) : Bijective (P.split I J) := by
  constructor
  · intro a b e
    obtain ⟨y,rfl⟩ := P.onto _ a
    obtain ⟨z,rfl⟩ := P.onto _ b
    have l : P.q I y = P.q I z := by
      simpa only [split, ContinuousMap.coe_mk, drop_q] using
        congrArg (fun p : P.Fiber I J => p.val.1) e
    have r : P.q J y = P.q J z := by
      simpa only [split, ContinuousMap.coe_mk, drop_q] using
        congrArg (fun p : P.Fiber I J => p.val.2) e
    obtain ⟨b,hl⟩ := (P.ker _ _ _).mp l
    exact (P.ker _ _ _).mpr ⟨b,fun k hk => hk.elim (hl k) (((P.ker _ _ _).mp r).2 k)⟩
  · rintro ⟨⟨a,b⟩,e⟩
    obtain ⟨y,rfl⟩ := P.onto _ a
    obtain ⟨z,rfl⟩ := P.onto _ b
    simp only [drop_q] at e
    obtain ⟨common,overlap⟩ := (P.ker _ _ _).mp e
    obtain ⟨t, base, l, r⟩ := hs I y z common
    have hI := (P.ker I t y).mpr ⟨base,l⟩
    have hJ : P.q J t = P.q J z := by
      refine (P.ker _ _ _).mpr ⟨base.trans common, fun k hk => ?_⟩
      by_cases hi : k ∈ I
      · exact (l _ hi).trans (overlap _ ⟨hi,hk⟩)
      · exact r _ hi
    refine ⟨P.q _ t, Subtype.ext ?_⟩
    simp only [split, ContinuousMap.coe_mk, drop_q, hI, hJ]

noncomputable def fiberHomeo [∀ K, CompactSpace (X K)] (hs : P.CanSplice) (I J : Rows) :
    X (I ∪ J) ≃ₜ P.Fiber I J :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (P.split_bijective hs I J)) (P.split I J).continuous

end Diagram
end Paper6
