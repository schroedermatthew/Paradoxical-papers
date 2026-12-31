import Mathlib.Data.Finset.Functor
import Paper7.PatchModel

/-! # Paper 7, §§11.3 and 13.1. Density transfer through finite models

A single fixed embedding tests only its own image. Here the model is
allowed to depend on the desired cylinder. All finitely many moves of
the array injection still have a common finite support in that model. -/

noncomputable section
open Set Function Classical Filter Topology
open Paper7.Arrays.Example (Γ T)
open Paper7.TreeGame (X generator as_word products)
namespace Paper7.Patch
variable {n : ℕ}

theorem dense_finite (hn : 2 ≤ n) {f : X n → X n} (hf : Measurable f) (hi : Injective f)
    (S : Finset (Γ n)) (step : ∀ x, Lists.Allowed S x (f x)) (V : Finset (Γ n)) :
    Dense {x | ∀ g ∈ V, g • x ∈ range f} := by
  choose w hw using (as_word (n := n))
  apply (TreeGame.dense_balls hn f hf hi S step (V.sup fun g => (w g).length)).mono
  intro x h g hg
  apply h g
  rw [products,Set.Finite.mem_toFinset]
  exact ⟨w g,Finset.le_sup (f := fun i => (w i).length) hg,hw g⟩

namespace Model
variable (P : Model n)

theorem supported (V : Finset (Γ n)) :
    ∃ F : Finset (Γ n), ∀ g ∈ V, ∀ x, Lists.Allowed F x (P.act g x) := by
  choose T hT using P.old_moves
  refine ⟨V.biUnion T,fun g hg x => ?_⟩
  obtain ⟨a,ha,e⟩ := hT g x
  exact ⟨a,Finset.mem_biUnion.mpr ⟨g,hg,ha⟩,e⟩

theorem dense_pull (hn : 2 ≤ n) (f : T n → T n) (hf : Measurable f) (hi : Injective f)
    (S : Finset (Γ n)) (hs : ∀ x, Lists.Allowed S x (f x)) (V : Finset (Γ n)) :
    Dense {x | ∀ g ∈ V, g • P.record x ∈ range f} := by
  let := Arrays.Example.countable n
  obtain ⟨w,_,hm,hp,he⟩ := Lists.first_move (fun g => (continuous_const_smul g).measurable)
    hf (S := S) hs
  let F (x : X n) := P.act (w (P.record x)) x
  have eq x : P.record (F x) = f (P.record x) := (P.equivariant _ _).trans (he _)
  have mi : Measurable F :=
    Ordering.measurable_switch (a := w ∘ P.record)
      (fun g => (hm g).preimage P.measurable_record) (fun g => P.act g) P.measurable_act
  have inj : Injective F := by
    intro x y e
    have a := hi ((eq x).symm.trans ((congrArg P.record e).trans (eq y)))
    unfold F at e
    rw [a] at e
    exact (P.act _).injective e
  obtain ⟨A,hA⟩ := P.supported S
  obtain ⟨B,hB⟩ := P.supported V
  apply (dense_finite hn mi inj A (fun x => hA _ (hp _) x) B).mono
  intro x hx g hg
  obtain ⟨u,hu,eu⟩ := hB g hg x
  obtain ⟨y,ey⟩ := hx u hu
  exact ⟨P.record y,(eq y).symm.trans ((congrArg P.record (ey.trans eu)).trans
    (P.equivariant g x))⟩

end Model

def ModelsEverywhere (n : ℕ) : Prop :=
  ∀ y : T n, ∀ F : Finset (Γ n), ∃ (P : Model n) (U : Set (X n)), IsOpen U ∧ U.Nonempty ∧
    ∀ x ∈ U, ∀ g ∈ F, (P.record x).val g = y.val g

theorem dense_from_models (hn : 2 ≤ n) (all : ModelsEverywhere n)
    (f : T n → T n) (hf : Measurable f) (hi : Injective f)
    (S : Finset (Γ n)) (hs : ∀ x, Lists.Allowed S x (f x)) (V : Finset (Γ n)) :
    Dense {x | ∀ g ∈ V, g • x ∈ range f} := by
  intro y
  have hit (F : Finset (Γ n)) : ∃ z : T n, (∀ g ∈ V, g • z ∈ range f) ∧
      ∀ g ∈ F, z.val g = y.val g := by
    obtain ⟨P,U,ho,hu,h⟩ := all y F
    obtain ⟨x,a,b⟩ := (P.dense_pull hn f hf hi S hs V).inter_open_nonempty _ ho hu
    exact ⟨P.record x,by assumption,h x (by assumption)⟩
  choose z hz he using hit
  have tend : Tendsto z atTop (𝓝 y) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro g
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({g} : Finset (Γ n))] with F h
    exact (he F g (h (Finset.mem_singleton_self _))).symm
  exact mem_closure_of_tendsto tend (Eventually.of_forall hz)

end Paper7.Patch
