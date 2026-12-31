import Paper9.AFConverseHome
import Paper9.GermInput
import Paper9.GermUnion

/-! The unnumbered equivalence following Theorem D in §4. For
relations with dense classes on Cantor space the three formulations
are equivalent. The tame formulation uses the manuscript's (T1)–(T3). -/

open Set TopologicalSpace
namespace Paper9
variable {X : Type} [TopologicalSpace X] {E : X → X → Prop}

def TameUnion (E : X → X → Prop) : Prop :=
  ∃ A : ℕ → X → X → Prop, (∀ n, Germ.TameInput (A n)) ∧
    (∀ n x y, A n x y → A (n+1) x y) ∧ ∀ x y, E x y ↔ ∃ n, A n x y

/-- A homeomorphic change of space preserves each of (T1)–(T3). -/
lemma Germ.TameInput.pull [T2Space X] [ZeroDimensionalSpace X] [WeaklyLocallyCompactSpace X]
    {Y : Type} [TopologicalSpace Y] (t : Germ.TameInput E) (H : Y ≃ₜ X) :
    Germ.TameInput (fun x y => E (H x) (H y)) := by
  refine ⟨⟨fun _ => t.eqv.refl _,fun h => t.eqv.symm h,
    fun h k => t.eqv.trans h k⟩,?_,?_,?_,?_⟩
  · exact fun x => (t.fin (H x)).preimage H.injective.injOn
  · obtain ⟨N,b⟩ := t.bound
    exact ⟨N,fun x => (ncard_le_ncard_of_injOn H (fun _ h => h)
      H.injective.injOn (t.fin (H x))).trans (b _)⟩
  · intro K k
    have c := (t.proper _ (k.image H.continuous)).image (H.symm.prodCongr H.symm).continuous
    have eq : (H.symm.prodCongr H.symm) '' {p : X × X | p.1 ∈ H '' K ∧ E p.1 p.2} =
        {p : Y × Y | p.1 ∈ K ∧ E (H p.1) (H p.2)} := by
      ext ⟨a,b⟩
      constructor
      · rintro ⟨⟨x,y⟩,⟨⟨z,hz,hx⟩,h⟩,e⟩
        change (H.symm x,H.symm y) = (a,b) at e
        change H z = x at hx
        subst x
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        simp only [mem_ofPred_eq,H.apply_symm_apply,H.symm_apply_apply]
        exact ⟨hz,h⟩
      · rintro ⟨ha,h⟩
        exact ⟨(H a,H b),⟨⟨a,ha,rfl⟩,h⟩,Prod.ext (H.symm_apply_apply a)
          (H.symm_apply_apply b)⟩
    rw [eq] at c
    exact c
  · apply Germ.T3.of_move
    intro x y h
    obtain ⟨f,e,m⟩ := t.move _ _ h
    refine ⟨H.trans (f.trans H.symm),?_,?_⟩
    · rw [Homeomorph.trans_apply,Homeomorph.trans_apply,e,H.symm_apply_apply]
    · intro z
      change E (H z) (H (H.symm (f (H z))))
      rw [H.apply_symm_apply]
      exact m _

variable [T2Space X] [CompactSpace X] [SecondCountableTopology X]

/-- Compactness gives a uniform bound on all class sizes of a
single tower relation. Its ambient moves are in particular charts. -/
lemma AFTower.tame (t : AFTower E) : Germ.TameInput E := by
  let : MetricSpace X := metrizableSpaceMetric X
  obtain ⟨N,b⟩ := Absorb.class_bound t
  exact ⟨t.equiv,fun x => (b x).1,⟨N,fun x => (b x).2⟩,
    fun _ c => ((c.isClosed.preimage continuous_fst).inter t.closed).isCompact,
    Germ.T3.of_move t.moves⟩

lemma IsAF.tameUnion (h : IsAF E) : TameUnion E := by
  obtain ⟨A,t,i,u⟩ := h
  exact ⟨A,fun n => (t n).tame,i,u⟩

variable [ZeroDimensionalSpace X]

lemma TameUnion.af (h : TameUnion E) : IsAF E := by
  obtain ⟨A,t,i,u⟩ := h
  rw [show E = fun x y => ∃ n, A n x y from funext fun x => funext fun y => propext (u x y)]
  exact Germ.proposition8 (fun n => (t n).tame) i

theorem isAF_iff_tameUnion : IsAF E ↔ TameUnion E :=
  ⟨IsAF.tameUnion,TameUnion.af⟩

variable [PerfectSpace X] [Nonempty X]

theorem singleHomeomorphism_iff_isAF (hd : ∀ x, Dense {y | E x y}) :
    SingleHomeomorphism E ↔ IsAF E :=
  ⟨singleHomeomorphism_isAF hd,fun h => theorem9 h hd⟩

/-- The equivalence immediately following the proof of Theorem D. -/
theorem theoremD_converse (hd : ∀ x, Dense {y | E x y}) :
    SingleHomeomorphism E ↔ TameUnion E :=
  (singleHomeomorphism_iff_isAF hd).trans isAF_iff_tameUnion

end Paper9
