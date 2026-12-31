import Paper7.OrderStable
import Paper7.AutoTheorem

/-!
# Paper 7, §10.3. Four-step limits and the obstruction from a section

First we produce lists for the actual automorphism of Theorem B(c).
The construction works for any Borel automorphism with infinite orbits.
Then we show that a Borel set meeting every group orbit and meeting each
forest component at most once produces a one-step compression.
-/

noncomputable section
open Classical Function Set Filter
namespace Paper7.Ordering.Markers
variable {X : Type} [MeasurableSpace X] (F : X ≃ᵐ X)

open Paper7.Auto

/-- The first point has position zero, the last point has position size - 1.
Between these two points the successor is F. The middle condition applies
to every noninitial point as well, since F is bijective. -/
def Approximated : Prop :=
  ∃ p l : ℕ → X → ℕ, (∀ k, Measurable (p k) ∧ Measurable (l k)) ∧
    (∀ k x, p k x < l k x ∧ k < l k x ∧
      (p k x + 1 = l k x ↔ p k (F x) = 0) ∧
      (p k x + 1 < l k x → p k (F x) = p k x + 1 ∧ l k (F x) = l k x)) ∧
    (∀ x, ∀ᶠ k in atTop, 0 < p k x ∧ p k x + 1 < l k x) ∧
    ∀ x, Tendsto (fun k => p k x) atTop atTop

theorem approximated [StandardBorelSpace X] (free : ∀ x (j : ℕ), 0 < j → F^[j] x ≠ x) :
    Approximated F := by
  obtain ⟨D,sep,ev⟩ := nested F free
  have interior (x) : ∀ᶠ k in atTop,
      0 < (D k).pos F x ∧ (D k).pos F x + 1 < (D k).size F x := by
    filter_upwards [ev x,ev (F x)] with k h₁ h₂
    have hp := mt ((D k).pos_zero F x).mp h₁
    have ht := mt ((D k).tail_zero F x).mp h₂
    unfold Cuts.size
    omega
  refine ⟨fun k => (D k).pos F,fun k => (D k).size F,fun k =>
    ⟨(D k).pos_borel F,(((D k).pos_borel F).add ((D k).tail_borel F)).add measurable_const⟩,
    ?_,interior,?_⟩
  · intro k x
    dsimp only
    refine ⟨by unfold Cuts.size; omega,(D k).size_gt F (sep k) x,?_,?_⟩
    · rw [(D k).pos_zero F,← (D k).tail_zero F]
      unfold Cuts.size
      omega
    · intro h
      have he : F x ∉ (D k).S := mt ((D k).tail_zero F x).mpr (by unfold Cuts.size at h; omega)
      obtain hp := (D k).pos_rise F x he
      obtain ht := (D k).tail_fall F x he
      exact ⟨hp,by unfold Cuts.size; omega⟩
  · intro x
    apply tendsto_atTop.2
    intro a
    induction a generalizing x with
    | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
    | succ a ih =>
      filter_upwards [ih (F.symm x),ev x] with k h hx
      have hp := (D k).pos_rise F (F.symm x) (by rwa [F.apply_symm_apply])
      rw [F.apply_symm_apply] at hp
      exact hp.symm ▸ Nat.succ_le_succ h

variable {G I : Type} [Group G] [MulAction G X]

/-- Stabilizing four-step lists with unbounded initial positions under the
hypotheses of Theorem B. Every aperiodic four-step automorphism works. -/
theorem theoremB_stable [StandardBorelSpace X] [TopologicalSpace X] [BorelSpace X]
    [ContinuousConstSMul G X] [CompactSpace X] [T2Space X] [Nonempty X] [Fintype I]
    (s : I → G) (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (no : ¬ Flow.HasProbability G X) : ∃ T : X ≃ᵐ X, FourStep s T ∧ Approximated T := by
  obtain ⟨T,h⟩ := theoremB_c_automorphism s hgen no
  exact ⟨T,h,approximated T (fun x _ => h.no_period x)⟩

/-- The section argument uses no freeness of the ambient group action.
The link assumption is all that is needed from the traversal. -/
theorem from_section [StandardBorelSpace X] (f : X → X) (hf : Measurable f)
    (r : X → ℕ) (hr : ∀ x, r x < r (f x)) (link : ∀ x, Meet F x (f x))
    (D : Set X) (hd : MeasurableSet D) (uniq : ∀ x ∈ D, ∀ y ∈ D, Meet F x y → x = y)
    (hit : ∀ x, ∃ g : G, g • x ∈ D) :
    ∃ u : X → X, Measurable u ∧ Injective u ∧ (∀ x, u x = x ∨ u x = f x) ∧
      (range u)ᶜ = D ∧ ∀ x, ∃ g : G, g • x ∉ range u := by
  have := hd.standardBorel
  let b : D × ℕ → X := fun p => f^[p.2] p.1.val
  have bm : Measurable b := measurable_switch
    (a := fun p : D × ℕ => p.2) (fun n => measurable_snd (measurableSet_singleton n))
    (fun n p => f^[n] p.1.val) (fun n => (hf.iterate n).comp
      (measurable_subtypeVal.comp measurable_fst))
  have bi : Injective b := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    change f^[i] x.val = f^[j] y.val at he
    have eq := uniq x x.property y y.property (Meet.lift (f := f) ⟨i,j,he⟩ link)
    have eq' : x = y := Subtype.ext eq
    subst y
    have hs : StrictMono (fun k => r (f^[k] x.val)) :=
      strictMono_nat_of_lt_succ fun n => by rw [iterate_succ_apply']; exact hr _
    rw [hs.injective (congrArg r he)]
  let u := fun x => if x ∈ range b then f x else x
  have step (x : D) (i : ℕ) : u (b (x,i)) = b (x,i+1) := by
    rw [show u (b (x,i)) = f (b (x,i)) from ite_eq_left (mem_range_self _)]
    exact (iterate_succ_apply' f i _).symm
  have fixed (x) (hx : x ∉ range b) : u x = x := ite_eq_right hx
  have hi : Injective u := by
    intro x y e
    by_cases hx : x ∈ range b
    · obtain ⟨⟨z,i⟩,rfl⟩ := hx
      rw [step] at e
      by_cases hy : y ∈ range b
      · obtain ⟨⟨w,j⟩,rfl⟩ := hy
        rw [step] at e
        obtain ⟨rfl,hij⟩ := Prod.mk.inj (bi e)
        rw [Nat.succ.inj hij]
      · rw [fixed y hy] at e
        exact (hy ⟨_,e⟩).elim
    rw [fixed x hx] at e
    by_cases hy : y ∈ range b
    · obtain ⟨⟨w,j⟩,rfl⟩ := hy
      rw [step] at e
      exact (hx ⟨_,e.symm⟩).elim
    rwa [fixed y hy] at e
  have om : (range u)ᶜ = D := by
    ext x
    constructor
    · intro hx
      by_cases hb : x ∈ range b
      · obtain ⟨⟨z,i⟩,rfl⟩ := hb
        cases i with
        | zero => exact z.property
        | succ i => exact (hx ⟨_,step z i⟩).elim
      exact (hx ⟨_,fixed x hb⟩).elim
    · intro hx
      rintro ⟨y,hy⟩
      have hx' : b (⟨x,hx⟩,0) = x := rfl
      by_cases hb : y ∈ range b
      · obtain ⟨⟨z,i⟩,rfl⟩ := hb
        rw [step] at hy
        exact Nat.succ_ne_zero i (congrArg Prod.snd (bi (hy.trans hx'.symm)))
      rw [fixed y hb] at hy
      exact hb ⟨_,hx'.trans hy.symm⟩
  exact ⟨u,Measurable.ite (bm.measurableEmbedding bi).measurableSet_range hf measurable_id,hi,
    fun x => by unfold u; split <;> simp,om,fun x => by
      obtain ⟨g,hg⟩ := hit x
      rw [← om] at hg
      exact ⟨g,hg⟩⟩

end Paper7.Ordering.Markers
