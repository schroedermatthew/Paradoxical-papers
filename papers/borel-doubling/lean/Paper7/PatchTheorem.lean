import Paper7.PatchWire
import Paper7.PatchWindow
import Paper7.PatchExtend
import Paper7.PatchLocal

/-! # Paper 7, §11 and §13.1. Dense image on the entire array space

We use a different Borel model on the rooted space for each cylinder.
Realize the physical arrows incident to the cylinder first. Extend their
colors to the other arrows, keeping the unused moves inside the window.
The simultaneous density theorem on X then applies to each model. -/

noncomputable section
open Set Function Filter Topology Classical
open Paper7.Arrays.Example (Γ T)
open Paper7.TreeGame (X)
namespace Paper7.Patch
variable {n : ℕ}

theorem models (hn : 2 ≤ n) : ModelsEverywhere n := by
  let : MetricSpace (X n) := TopologicalSpace.metrizableSpaceMetric _
  apply from_windows
  intro y F
  obtain ⟨A,V,_,use⟩ := local_rule y F
  obtain ⟨U,s,u,R,ho,hu,sep,copy,hr⟩ := rewire hn (physical y) A V
  obtain ⟨W,c,r,S,mw,mc,mr,ir,id0,links,outside,hS,read⟩ := use U s u ho sep copy
  have widen (a : X n × Fin n) : Lists.Allowed (R ∪ S) a.1 (u a).1 := by
    obtain ⟨g,hg,e⟩ := hr a
    exact ⟨g,Finset.mem_union_left _ hg,e⟩
  have widen' (i x) : Lists.Allowed (R ∪ S) x (r i x) := by
    obtain ⟨g,hg,e⟩ := hS i x
    exact ⟨g,Finset.mem_union_right _ hg,e⟩
  obtain ⟨d,q,L,md,mq,iq,h0,eq,bound,move,color⟩ :=
    extend u W mw c mc r mr ir id0 links outside (R ∪ S) widen widen'
  let P : Model n := ⟨u,d,q,L,md,mq,iq,h0,eq,bound⟩
  refine ⟨P,s,U,ho,hu,fun x hx g hg => ?_⟩
  obtain ⟨hw,first,second,step⟩ := read g hg x hx
  exact ⟨fun j => Prod.ext ((color _ hw j).trans (first j)) (second j),
    fun i hi => (move _ hw i).trans (step i hi)⟩

theorem array_dense_balls (hn : 2 ≤ n) (f : T n → T n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (hs : ∀ x, ∃ g ∈ S, g • x = f x)
    (V : Finset (Γ n)) : Dense {x | ∀ g ∈ V, g • x ∈ range f} :=
  dense_from_models hn (models hn) f hf hi S hs V

/-- Theorem C, the dense-image assertion for all arrays. -/
theorem array_dense_image (hn : 2 ≤ n) (f : T n → T n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (hs : ∀ x, ∃ g ∈ S, g • x = f x) :
    DenseRange f := by
  apply (array_dense_balls hn f hf hi S hs {1}).mono
  intro x hx
  simpa using hx 1 (Finset.mem_singleton_self _)

theorem array_regularity (hn : 2 ≤ n) (f : T n → T n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (step : ∀ x, ∃ g ∈ S, g • x = f x)
    (hit : ∀ x, ∃ g : Γ n, g • x ∉ range f) :
    DenseRange f ∧ (∀ K : ℕ → Set (T n), (∀ i, IsClosed (K i)) → (range f)ᶜ ≠ ⋃ i, K i) ∧
    (∃ U : Set (T n), IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, ¬ContinuousAt f x) ∧
    (¬ ∃ v : ℕ → T n → T n, (∀ i, Continuous (v i)) ∧
      ∀ x, Tendsto (fun i => v i x) atTop (𝓝 (f x))) := by
  let : Nonempty (T n) := Arrays.Example.nonempty n (by omega)
  let : Countable (Γ n) := Arrays.Example.countable n
  have d := array_dense_image hn f hf hi S step
  refine ⟨d,Barrier.omitted_not_Fsigma d hit,Barrier.discontinuous_open S step d hit,?_⟩
  rintro ⟨v,hv,e⟩
  exact Barrier.not_baire_one S step d hit v hv e

end Paper7.Patch
