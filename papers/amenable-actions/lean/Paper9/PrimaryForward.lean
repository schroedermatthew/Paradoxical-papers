import Paper9.PrimaryProduct

/-! Section 5.3, Lemma 11(a) implies (b). Each new factor consumes one
of the finitely many witnesses for condition (I) at the identity. This
gives the decomposition without invoking the classification theorem. -/

open Set
namespace Paper9

variable {A : Type} [CommGroup A]

theorem decompose_divisible (tor : ∀ x : A, IsOfFinOrder x) (div : HasRoots A)
    (h : ConditionI A) : PrueferProduct A := by
  classical
  obtain ⟨D,avoid,hit⟩ := h ⊥
  let rest (K : Subgroup A) := D.filter (fun d => d ∉ K)
  have step (K : Subgroup A) (hK : PrueferProduct K) (ne : K ≠ ⊤) :
      ∃ J : Subgroup A, PrueferProduct J ∧ (rest J).card < (rest K).card := by
    obtain ⟨P,hp,hd,hne⟩ := Tower.new_factor tor div K ne hK.prime_root
    obtain ⟨d,hdD,hdP⟩ := hit P hne
    have hn : d ∉ K := fun e => avoid d hdD (Subgroup.disjoint_def.mp hd hdP e)
    refine ⟨P ⊔ K,PrueferProduct.join hp hK hd,Finset.card_lt_card ?_⟩
    constructor
    · intro a ha
      obtain ⟨haD,haK⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨haD,fun he => haK ((le_sup_right : K ≤ P ⊔ K) he)⟩
    · intro back
      have e := Finset.mem_filter.mp (back (Finset.mem_filter.mpr ⟨hdD,hn⟩))
      exact e.2 ((le_sup_left : P ≤ P ⊔ K) hdP)
  have finish (n : ℕ) (K : Subgroup A) (hK : PrueferProduct K)
      (bound : (rest K).card ≤ n) : PrueferProduct A := by
    induction n generalizing K with
    | _ =>
      by_cases he : K = ⊤
      · exact hK.transport ((MulEquiv.subgroupCongr he).trans Subgroup.topEquiv)
      obtain ⟨J,hJ,hlt⟩ := step K hK he
      first
      | omega
      | rename_i n ih
        exact ih J hJ (by omega)
  exact finish _ ⊥ PrueferProduct.trivial le_rfl

theorem abelian_decomposition (h : ConditionI A) (tor : ∀ x : A, IsOfFinOrder x) :
    ∃ D : Subgroup A, D.FiniteIndex ∧ PrueferProduct D := by
  obtain ⟨D,hD,div⟩ := divisible_core h
  have t (x : D) : IsOfFinOrder x := by
    rw [← orderOf_pos_iff,← Subgroup.orderOf_coe]
    exact orderOf_pos_iff.mpr (tor x)
  exact ⟨D,hD,decompose_divisible t div (h.of_injective D.subtype D.subtype_injective)⟩

theorem central_pruefer {G : Type} [Group G] (lf : LocallyFiniteGroup G) (h : ConditionI G) :
    CentralPruefer G := by
  let Z := Subgroup.center G
  have hz : Z.FiniteIndex := center_finiteIndex lf h
  let : CommGroup Z :=
    { (inferInstance : Group Z) with
      mul_comm x y := Subtype.ext (Subgroup.mem_center_iff.mp y.property x) }
  have t (x : Z) : IsOfFinOrder x := by
    rw [← orderOf_pos_iff,← Subgroup.orderOf_coe]
    exact orderOf_pos_iff.mpr (lf.torsion x)
  obtain ⟨D,hd,hp⟩ := abelian_decomposition (A := ↥Z)
    (h.of_injective Z.subtype Z.subtype_injective) t
  refine ⟨D.map Z.subtype,Subgroup.map_subtype_le D,?_,
    hp.transport (D.equivMapOfInjective _ Z.subtype_injective)⟩
  rw [Subgroup.finiteIndex_iff,Subgroup.index_map_subtype]
  exact mul_ne_zero (Subgroup.finiteIndex_iff.mp hd) (Subgroup.finiteIndex_iff.mp hz)

end Paper9
