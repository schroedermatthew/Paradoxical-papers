import Paper7.StoneWeight
import Paper7.StonePeel

/-! # Matching outside finite cores by topological amenability

Use an almost equivariant family on the original action. Take a uniform
finite truncation and enlarge it by all single steps, so both endpoints
of each comparison see the same anchors on the smaller truncation.
-/
open Function Set TopologicalSpace Classical
open scoped lp
noncomputable section
namespace Paper7.Stone.Ports
variable {V G X : Type} [TopologicalSpace V] [CompactSpace V] [ZeroDimensionalSpace V]
    [Group G] [TopologicalSpace X] [MulAction G X]
    (P : Ports V)

theorem outside (am : Amenable G X) (L : P.Labels G X) :
    ∃ s : V → Option (Fin 3), IsLocallyConstant s ∧ P.Valid s ∧
      ∀ x, s x = none → P.Core x := by
  let E := (finite_iUnion (fun i => (L.cstep i).range_finite)).toFinset
  have step (x : V) (i : Fin 3) : L.step x i ∈ E :=
    by
      simp only [E, Set.Finite.mem_toFinset,mem_iUnion]
      exact ⟨i,x,rfl⟩
  obtain ⟨a,ca,nn,mass,err⟩ := am E (1/10) (by norm_num)
  let p := a ∘ L.pt
  have cp : Continuous p := ca.comp L.cpt
  have pos : ∀ x g, 0 ≤ p x g := fun x => nn (L.pt x)
  have prob : ∀ x, HasSum (p x) 1 := fun x => mass (L.pt x)
  obtain ⟨F,large⟩ := truncate p cp pos prob
  let D := F ∪ E.biUnion (fun t => F.image (fun g => t*g))
  have sub : F ⊆ D := Finset.subset_union_left
  have incl (x : V) (i : Fin 3) (g : G) (hg : g ∈ F) : L.step x i * g ∈ D :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_,step x i,Finset.mem_image.mpr ⟨g,hg,rfl⟩⟩)
  obtain ⟨b,bad,cb,cd,core,cover⟩ := P.peel L D
  obtain ⟨f,cf,low⟩ := small (weight D p b) (continuous_weight D p b cp cb)
    (weight_sum D p b pos prob)
  let s (x : V) : Option (Fin 3) := if bad x then none else some (f x)
  have pick {x i} (e : s x = some i) : bad x = false ∧ f x = i := by
    cases h : bad x <;> simp [s,h] at e ⊢
    exact e
  refine ⟨s,(cd.prodMk cf).comp (fun z => if z.1 then none else some z.2),?_,?_⟩
  · intro x i hx hi hy
    obtain ⟨bx,fx⟩ := pick hx
    obtain ⟨by',fy⟩ := pick hy
    have close : ‖p (P.dst x i) - translate (L.step x i) (p x)‖ < 1/10 := by
      simp only [p,comp_apply,L.move x i hi]
      exact err _ (step x i) _
    have h := weight_pair D p b pos F sub x (P.dst x i) i (P.rev x i) (L.step x i)
      (incl x i) (large x) close (fun g hg => cover x i hi bx by' g (sub hg) (incl x i g hg))
    have u := low x
    have v := low (P.dst x i)
    rw [fx] at u
    rw [fy] at v
    linarith
  · intro x hx
    apply core
    by_contra e
    simp [s,e] at hx

end Paper7.Stone.Ports
