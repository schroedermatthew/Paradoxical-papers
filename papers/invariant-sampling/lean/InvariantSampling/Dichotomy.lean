import InvariantSampling.Stages
import InvariantSampling.Realization

/-! §3. The selector form of Glimm–Effros for countable Borel relations. -/
open Filter Set Topology MeasureTheory
namespace InvariantSampling
namespace Fusion
variable {X : Type} [MetricSpace X] {E : Setoid X} {z : X} {A : Action E z}
    (s : ℕ → Stage E z) (hs : ∀ n, Next A n (s n) (s (n+1)))
    (f : Bits → X) (lim : ∀ a, Tendsto (fun n => (s n).W a z) atTop (𝓝 (f a)))
    (mem : ∀ a n, f a ∈ (s n).W a '' (s n).K)
include hs

include lim in
theorem same (a b : Bits) (e : Menus.SameTail a b) : E.r (f a) (f b) := by
  obtain ⟨n,h⟩ := eventually_atTop.1 e
  let v (a : Bits) := ((s n).W a).symm
  have eq (m : ℕ) (hm : n ≤ m) (x : X) :
      v a ((s m).W a x) = v b ((s m).W b x) := by
    induction m,hm using Nat.le_induction generalizing x with
    | base => simp [v]
    | succ m hm ih =>
      obtain ⟨g,hg⟩ := (hs m).1
      rw [hg,hg,h m hm]
      apply ih
  have ea := (v a).continuous.continuousAt.tendsto.comp (lim a)
  have eb := (v b).continuous.continuousAt.tendsto.comp (lim b)
  have hv : v a (f a) = v b (f b) := tendsto_nhds_unique
    (ea.congr' ((eventually_ge_atTop n).mono fun m hm => eq m hm z)) eb
  have rel (u : Bits) : E.r (v u (f u)) (f u) := by
    simpa only [v,Homeomorph.apply_symm_apply] using (s n).moves u (v u (f u))
  exact E.trans (E.symm (rel a)) (hv.symm ▸ rel b)

include mem in
theorem must_agree (a b : Bits) (i : ℕ) (e : A.T i (f a) = f b)
    (n : ℕ) (hn : i ≤ n) : a n = b n := by
  have sep := (hs n).2.2.2
  cases ha : a n <;> cases hb : b n
  · rfl
  · exact (sep a b ha hb _ (mem a _) _ (mem b _) i hn e).elim
  · have rev : A.T i (f b) = f a := by rw [← e,A.inv i _]
    exact (sep b a hb ha _ (mem b _) _ (mem a _) i hn rev).elim
  · rfl

omit hs in
theorem reduction [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    (B : Action E z) :
    ∃ g : Bits → X, Measurable g ∧ Function.Injective g ∧
      ∀ a b, E.r (g a) (g b) ↔ Menus.SameTail a b := by
  obtain ⟨u,step⟩ := stages B
  choose g hg inside using limit u step
  have mg : Measurable g := measurable_of_tendsto_metrizable
    (f := fun n a => (u n).W a z) (fun n => ((u n).cont z).measurable)
    (tendsto_pi_nhds.mpr hg)
  refine ⟨g,mg,fun a b eq => funext fun n => ?_,fun a b => ⟨fun e => ?_,same u step g hg a b⟩⟩
  · exact must_agree u step g inside a b 0 ((B.first _).trans eq) n (Nat.zero_le _)
  obtain ⟨i,hi⟩ := (B.covers _ _).mp e
  exact eventually_atTop.2 ⟨i,must_agree u step g inside a b i hi⟩

end Fusion

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}

theorem Enumeration.glimmEffros (a : Enumeration E) : Menus.GlimmEffros E := by
  intro ns
  obtain ⟨b,id0,inv⟩ := a.involutions
  obtain ⟨t,pt,bt,ct⟩ := b.realize
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨z,hz⟩ := b.crowded ns
  let T (i : ℕ) : X ≃ₜ X := ⟨(inv i).toPerm _,ct i,ct i⟩
  exact Fusion.reduction (z := z) (E := E) ⟨T,id0,inv,b.covers,hz⟩

end InvariantSampling
