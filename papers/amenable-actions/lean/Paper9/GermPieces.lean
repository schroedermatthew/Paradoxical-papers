import Paper9.GermCompact

/-! Disjoint saturated pieces and their coordinate changes. No local
choice is required on the residual set, where all classes are singletons. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}


structure Pieces (E : Tame X) (s : Set X) (J : Type) where
  u : J → Set X
  w : J → Set X
  ws : ∀ j, w j ⊆ u j
  us : ∀ j, u j ⊆ s
  wc : ∀ j, IsOpen (w j)
  sat : ∀ j, Sat E s (w j)
  disj : ∀ {j k x}, x ∈ w j → x ∈ w k → j = k
  cover : ∀ {x y}, x ∈ s → y ∈ s → E.r x y → x ≠ y → ∃ j, x ∈ w j

def Resolved {I : Type} (A : I → Atlas E s) (u : Set X) : Prop :=
  ∃ T : Atlas E u, T.Full ∧ ∀ i, ∃ a : H X,
    (∀ x, E.r x (a x)) ∧ (∀ x ∉ u, a x = x) ∧
    ∀ {f : H X} {x}, x ∈ u → f (a x) ∈ u → (A i).has f (a x) → T.has (adjust a f) x

theorem pieces [SecondCountableTopology X] {I : Type} (A : I → Atlas E s)
    (local' : ∀ x ∈ s, ∀ y ∈ s, E.r x y → x ≠ y →
      ∃ v : Set X, IsClopen v ∧ v ⊆ s ∧ Sat E s v ∧ x ∈ v ∧ Resolved A v) :
    ∃ (J : Type) (P : Pieces E s J), ∀ j, Resolved A (P.u j) := by
  classical
  let V := {v : Set X | IsClopen v ∧ v ⊆ s ∧ Sat E s v ∧ Resolved A v}
  obtain ⟨L,hsub,hL,heq⟩ := isOpen_biUnion_countable V id fun _ hv => hv.1.2
  let : Countable L := hL.to_subtype
  obtain ⟨n,hn⟩ := exists_injective_nat L
  let w (j : L) := j.1 \ ⋃ k ∈ n ⁻¹' Iio (n j), (k : L).1
  have wf (j : L) : (n ⁻¹' Iio (n j)).Finite := (finite_Iio _).preimage hn.injOn
  have mem (j : L) {x : X} : x ∈ w j ↔ x ∈ j.1 ∧ ∀ k : L, x ∈ k.1 → n j ≤ n k := by
    exact ⟨fun h => ⟨h.1,fun k hk => le_of_not_gt fun lt =>
      h.2 (mem_iUnion₂.mpr ⟨k,lt,hk⟩)⟩,fun h => ⟨h.1,fun bad => by
      obtain ⟨k,lt,hk⟩ := mem_iUnion₂.mp bad; exact (not_lt_of_ge (h.2 k hk)) lt⟩⟩
  refine ⟨L,⟨Subtype.val,w,fun _ => sdiff_subset,fun j => (hsub j.2).2.1,
    ?_,?_,?_,?_⟩,fun j => (hsub j.2).2.2.2⟩
  · exact fun j => ((hsub j.2).1.diff ((wf j).isClopen_biUnion
      (fun k _ => (hsub k.2).1))).2
  · intro j x hx y hy r
    obtain ⟨hx',min'⟩ := (mem j).mp hx
    exact (mem j).mpr ⟨(hsub j.2).2.2.1 hx' hy r,fun k hk =>
      min' k ((hsub k.2).2.2.1 hk ((hsub j.2).2.1 hx') (E.eqv.symm r))⟩
  · intro j k x h g
    exact hn (le_antisymm (((mem j).mp h).2 _ g.1) (((mem k).mp g).2 _ h.1))
  · intro x y hx hy r ne
    obtain ⟨v,hv,vs,sv,xv,res⟩ := local' x hx y hy r ne
    have h : x ∈ ⋃ i ∈ L, id i := by
      rw [heq]; exact mem_iUnion₂.mpr ⟨v,⟨hv,vs,sv,res⟩,xv⟩
    obtain ⟨a,ha,hx'⟩ := mem_iUnion₂.mp h
    have hm : ∃ m, ∃ k : L, x ∈ k.1 ∧ n k = m := ⟨_,⟨a,ha⟩,hx',rfl⟩
    obtain ⟨k,hk,e⟩ := Nat.find_spec hm
    exact ⟨k,(mem k).mpr ⟨hk, fun l hl => e.trans_le (Nat.find_min' hm ⟨l,hl,rfl⟩)⟩⟩

namespace Pieces
variable {J : Type} (P : Pieces E s J)
variable [T2Space X] [LocallyCompactSpace X] [E.Proper] [ZeroDimensionalSpace X]

theorem glue_map (hs : IsClopen s) (a : J → H X) (ha : ∀ j x, E.r x (a j x))
    (ho : ∀ j x, x ∉ P.u j → a j x = x) :
    ∃ b : H X, (∀ x, E.r x (b x)) ∧ (∀ x, (¬ ∃ j, x ∈ P.w j) → b x = x) ∧
      ∀ j x, x ∈ P.w j → b x = a j x := by
  classical
  let f (x : X) := if h : ∃ j, x ∈ P.w j then a h.choose x else x
  have on' (j : J) (x) (hx : x ∈ P.w j) : f x = a j x := by
    have h : ∃ j, x ∈ P.w j := ⟨j,hx⟩
    simp only [f,dite_eq_left h,P.disj h.choose_spec hx]
  have off (x) (h : ¬ ∃ j, x ∈ P.w j) : f x = x := dite_eq_right h
  have move (x) : E.r x (f x) := by
    unfold f; split
    · exact ha _ _
    · exact E.eqv.refl _
  have fs (x) (hx : x ∈ s) : f x ∈ s := by
    by_cases h : ∃ j, x ∈ P.w j
    · obtain ⟨j,hj⟩ := h
      rw [on' j _ hj]
      exact P.us _ (supported (ho j) (P.ws _ hj))
    · rwa [off x h]
  have fo (x) (hx : x ∉ s) : f x = x := off _ fun ⟨j,h⟩ => hx (P.us _ (P.ws _ h))
  have inj : Function.Injective f := by
    intro x y e
    by_cases hx : x ∈ s
    · have hy : y ∈ s := by
        by_contra h
        exact h (by rw [← fo y h,← e]; exact fs x hx)
      by_contra ne
      have r := E.eqv.trans (move x) (E.eqv.symm (show E.r y (f x) by rw [e]; exact move _))
      obtain ⟨j,hj⟩ := P.cover hx hy r ne
      rw [on' j x hj,on' j y (P.sat j hj hy r)] at e
      exact ne ((a j).injective e)
    · by_cases hy : y ∈ s
      · exact (hx (by rw [← fo x hx,e]; exact fs y hy)).elim
      · rwa [fo x hx,fo y hy] at e
  have cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : ∃ j, x ∈ P.w j
    · obtain ⟨j,hj⟩ := h
      apply (a j).continuous.continuousAt.congr_of_eventuallyEq
      filter_upwards [(P.wc j).mem_nhds hj] with z hz using on' j _ hz
    by_cases hx : x ∈ s
    · change Tendsto f _ (𝓝 (f x))
      rw [off x h,tendsto_nhds]
      intro v hv xv
      have subset : slice E s x ⊆ v := by
        rintro y ⟨hy,r⟩
        by_cases eq : x = y
        · rwa [← eq]
        exact (h (P.cover hx hy r eq)).elim
      obtain ⟨u,hu,us,sat,xu,uv⟩ := shrink hs hx hv subset
      exact mem_of_superset (hu.2.mem_nhds xu) fun z hz => uv (sat hz (fs z (us hz)) (move z))
    · apply continuousAt_id.congr_of_eventuallyEq
      filter_upwards [hs.1.isOpen_compl.mem_nhds hx] with z hz using fo z hz
  obtain ⟨b,hb⟩ := homeo_of_move cont inj move
  exact ⟨b,fun x => by rw [hb]; exact move x,fun x h => (hb x).trans (off x h),
    fun j x hx => (hb x).trans (on' _ _ hx)⟩

end Pieces
end Paper9.Germ
