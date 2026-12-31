import Paper7.GreedyLift
import Paper7.BarrierLoops

/-! # Paper 7, §4.3. The two compression radii -/

noncomputable section
open Function Set Classical Paper7.Threshold Paper7.Arrows
open Paper7.Arrays.Example (Γ T Alphabet step step_mul_self)
namespace Paper7.TreeGame
variable {n d : ℕ}

theorem original (n : ℕ) : ∃ u : Rule (T n) n, ∀ a : Arrows.E (T n) n,
    ∃ i : Alphabet n, step n i • a.1 = (u a).1 := by
  let := Arrays.Example.countable n
  let : MetricSpace (T n) := TopologicalSpace.metrizableSpaceMetric _
  let l := Arrays.label (n := n) (step n)
  have h : IsLocallyConstant (fun a : T n × Fin n => a.1.val 1 a.2) := by
    apply (IsLocallyConstant.iff_continuous _).mpr
    apply continuous_prod_of_discrete_right.mpr
    exact fun _ => (continuous_apply _).comp ((continuous_apply 1).comp continuous_subtypeVal)
  have lc : IsLocallyConstant l := h.comp fun a => (step n a.1,a.2)
  let e := Equiv.ofBijective (dispatch l) (Arrays.bijective (step n))
  have he : Measurable e := measurable_dispatch (fun g => (continuous_const_smul g).measurable)
    lc.range_finite (fun t => (lc.isClopen_fiber t).1.measurableSet)
  have hi : Measurable e.symm := by
    apply (he.measurableEmbedding e.injective).measurable_comp_iff.mp
    rw [show e ∘ e.symm = id from funext e.apply_symm_apply]
    exact measurable_id
  exact ⟨⟨e,he,hi⟩,fun a => ⟨(a.1.val 1 a.2).1,rfl⟩⟩

theorem short {u : Rule (T n) n} (h : ∀ a : Arrows.E (T n) n, ∃ i : Alphabet n, step n i • a.1 = (u a).1)
    {x y} (e : Hop u x y) :
    ∃ w : List (Palette n), w.length ≤ 1 ∧ (w.map generator).prod • x = y := by
  have aux (i : Alphabet n) (z : T n) :
      ∃ w : List (Palette n), w.length ≤ 1 ∧ (w.map generator).prod • z = step n i • z := by
    cases i using Fin.cases with
    | zero => exact ⟨[],by simp [step]⟩
    | succ c => exact ⟨[c],by simp [generator]⟩
  rcases e with rfl|⟨a,h'⟩
  · exact ⟨[],by simp⟩
  obtain ⟨i,hi⟩ := h a
  rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [← hi]
    exact aux _ _
  · obtain ⟨w,hw,he⟩ := aux i (u a).1
    exact ⟨w,hw,by rw [he,← hi,← mul_smul,step_mul_self,one_smul]⟩

theorem double_radius {f : X n → X n} (h : Within n d f) :
    ∃ F : T n → T n, Within n (2*d) F := by
  let := Arrays.Example.countable n
  let : MetricSpace (T n) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨u,hu⟩ := original n
  obtain ⟨v,nl,dist⟩ := eliminate_loops u
  obtain ⟨c,hc,hp⟩ := coloring v
  let p : Painting v := ⟨c,hc,hp⟩
  apply p.lift nl _ h
  intro i x
  have a : ∃ z, Hop u x z ∧ Hop u z (p.flip i x) := by
    rcases p.hop i x with eq|⟨b,⟨e,t⟩|⟨e,t⟩⟩
    · exact ⟨x,.inl rfl,.inl eq⟩
    · rw [← t,← e]
      exact dist b
    · obtain ⟨z,h₁,h₂⟩ := dist b
      rw [← e,← t]
      exact ⟨z,h₂.symm,h₁.symm⟩
  obtain ⟨z,hx,hy⟩ := a
  obtain ⟨r,hr,er⟩ := short hu hx
  obtain ⟨s,hs,es⟩ := short hu hy
  exact ⟨s ++ r,by rw [List.length_append];omega,
    by rw [List.map_append,List.prod_append,mul_smul,er,es]⟩

theorem radius_comparison [NeZero n] :
    least n (X n) ≤ least n (T n) ∧ least n (T n) ≤ 2 * least n (X n) := by
  refine ⟨radius_le,?_⟩
  let J := {d : ℕ // ∃ f : X n → X n, Within n d f}
  cases isEmpty_or_nonempty J with
  | inl h =>
    have e : least n (X n) = ⊤ := iInf_of_empty _
    simp [e]
  | inr h =>
    obtain ⟨⟨r,f,hf⟩,he⟩ := ENat.exists_eq_iInf (fun j : J => (j.val : ℕ∞))
    change (r : ℕ∞) = least n (X n) at he
    rw [← he,← Nat.cast_ofNat (R := ℕ∞) (n := 2),← Nat.cast_mul]
    exact iInf_le (fun i : {d : ℕ // ∃ f : T n → T n, Within n d f} => (i.val : ℕ∞))
      ⟨2*r,double_radius hf⟩

end Paper7.TreeGame
