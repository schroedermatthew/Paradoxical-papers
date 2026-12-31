import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Paper9.ShiftDefs

/-! §5.3. The finite hitting sets of (I) force descending chains to
stabilize. They also give only finitely many finite subgroups of bounded
size. In a locally finite group this makes every conjugacy class finite. -/

open Set Filter
namespace Paper9

variable {G : Type} [Group G]

theorem ConditionI.stationary (h : ConditionI G) (L : ℕ → Subgroup G)
    (dec : Antitone L) : ∀ᶠ n in atTop, L n = ⨅ j, L j := by
  let H := ⨅ j, L j
  obtain ⟨D,avoid,hit⟩ := h H
  have hd : ∀ᶠ n in atTop, ∀ d ∈ D, d ∉ L n := by
    refine (eventually_all_finite D.finite_toSet).mpr ?_
    intro d hd
    obtain ⟨j,hj⟩ : ∃ j, d ∉ L j := by
      by_contra! hn
      exact avoid d hd (Subgroup.mem_iInf.mpr hn)
    filter_upwards [eventually_ge_atTop j] with n hn
    exact fun he => hj (dec hn he)
  filter_upwards [hd] with n hn
  exact ((iInf_le L n).eq_or_lt.resolve_right fun hlt => by
    obtain ⟨d,hd,hmem⟩ := hit _ hlt
    exact hn d hd hmem).symm

/-- Grow H one element at a time. Every strict step consumes at least
one of the remaining places in a subgroup of size at most k. -/
private theorem bounded_overgroups (h : ConditionI G) (k n : ℕ) (H : Subgroup G)
    (hn : k ≤ (H : Set G).ncard + n) :
    {K : Subgroup G | H ≤ K ∧ (K : Set G).Finite ∧ (K : Set G).ncard ≤ k}.Finite := by
  induction n generalizing H with
  | zero =>
    apply (finite_singleton H).subset
    rintro K ⟨hle,hfin,hcard⟩
    exact (hle.eq_or_lt.resolve_right fun hlt => by
      have ht := ncard_lt_ncard (show (H : Set G) ⊂ (K : Set G) from hlt) hfin
      omega).symm
  | succ n ih =>
    obtain ⟨D,avoid,hit⟩ := h H
    let J (d : G) := H ⊔ Subgroup.zpowers d
    let A (d : G) := {K : Subgroup G | J d ≤ K ∧ (K : Set G).Finite ∧ (K : Set G).ncard ≤ k}
    have hf (d : G) (hd : d ∈ D) : (A d).Finite := by
      by_cases he : (J d : Set G).Finite
      · have hlt : H < J d := lt_of_le_of_ne le_sup_left (fun eq =>
          avoid d hd (eq.symm ▸ (show d ∈ J d from
            (le_sup_right : Subgroup.zpowers d ≤ J d) (Subgroup.mem_zpowers d))))
        have hc := ncard_lt_ncard (show (H : Set G) ⊂ (J d : Set G) from hlt) he
        exact ih (J d) (by omega)
      · apply finite_empty.subset
        rintro K ⟨hle,hfin,_⟩
        exact (he (hfin.subset hle)).elim
    apply ((D.finite_toSet.biUnion (t := A) hf).insert H).subset
    rintro K ⟨hle,hfin,hcard⟩
    rcases hle.eq_or_lt with he|hlt
    · exact Or.inl he.symm
    obtain ⟨d,hd,hk⟩ := hit K hlt
    exact Or.inr (mem_iUnion₂.mpr ⟨d,hd,sup_le hle (Subgroup.zpowers_le.mpr hk),hfin,hcard⟩)

theorem ConditionI.bounded_subgroups (h : ConditionI G) (k : ℕ) :
    {K : Subgroup G | (K : Set G).Finite ∧ (K : Set G).ncard ≤ k}.Finite := by
  exact (bounded_overgroups h k k ⊥ (by omega)).subset fun _ hK => ⟨bot_le,hK⟩

theorem finite_conjugates (hf : LocallyFiniteGroup G) (h : ConditionI G) (g : G) :
    (Set.range fun a : G => a*g*a⁻¹).Finite := by
  let H := Subgroup.zpowers g
  have hH : (H : Set G).Finite := by
    simpa only [H, Subgroup.zpowers_eq_closure, Finset.coe_singleton] using hf {g}
  apply ((h.bounded_subgroups (H : Set G).ncard).biUnion
    (t := fun K : Subgroup G => (K : Set G)) (fun _ hK => hK.1)).subset
  rintro _ ⟨a,rfl⟩
  let f := MulAut.conj a
  refine mem_iUnion₂.mpr ⟨H.map f.toMonoidHom, ⟨hH.image f, ?_⟩, g,
    Subgroup.mem_zpowers g, rfl⟩
  exact (Set.ncard_image_of_injective (H : Set G) f.injective).le

/-- In (I) it suffices to test the center against finitely many elements.
Pick a noncommutation witness for each forbidden element. -/
theorem center_finiteIndex (hf : LocallyFiniteGroup G) (h : ConditionI G) :
    (Subgroup.center G).FiniteIndex := by
  classical
  let Z := Subgroup.center G
  obtain ⟨D,avoid,hit⟩ := h Z
  have hw (d : D) : ∃ g : G, g*d.val ≠ d.val*g := by
    by_contra! hall
    exact avoid _ d.property (Subgroup.mem_center_iff.mpr hall)
  choose w hw using hw
  have he : Subgroup.centralizer (Set.range w) ≤ Z := by
    have hl : Z ≤ Subgroup.centralizer (Set.range w) :=
      fun _ hz => Subgroup.mem_centralizer_iff.mpr fun g _ => Subgroup.mem_center_iff.mp hz g
    rcases hl.eq_or_lt with eq|hlt
    · exact eq.ge
    obtain ⟨d,hd,hc⟩ := hit _ hlt
    exact (hw ⟨d,hd⟩ (Subgroup.mem_centralizer_iff.mp hc _ ⟨⟨d,hd⟩,rfl⟩)).elim
  let F (d : D) (a : G) := a * w d * a⁻¹
  let : ∀ d, Finite (Set.range (F d)) := fun d => (finite_conjugates hf h _).to_subtype
  let f : (G ⧸ Z) → ∀ d, Set.range (F d) :=
    fun q d => ⟨F d q.out, q.out, rfl⟩
  have hi : Function.Injective f := by
    intro a b hab
    have hz : a.out⁻¹ * b.out ∈ Z := by
      apply he
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨d,rfl⟩
      have e : a.out * w d * a.out⁻¹ = b.out * w d * b.out⁻¹ :=
        congrArg Subtype.val (congrFun hab d)
      calc
        _ = a.out⁻¹ * (a.out * w d * a.out⁻¹) * b.out := by group
        _ = a.out⁻¹ * (b.out * w d * b.out⁻¹) * b.out := by rw [e]
        _ = _ := by group
    exact a.out_eq.symm.trans ((QuotientGroup.eq.mpr hz).trans b.out_eq)
  let : Finite (G ⧸ Z) := Finite.of_injective f hi
  exact Subgroup.finiteIndex_of_finite_quotient

end Paper9
