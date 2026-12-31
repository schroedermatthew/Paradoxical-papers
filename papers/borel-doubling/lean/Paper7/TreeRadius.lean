import Mathlib.Data.Set.Finite.List
import Paper7.TreeSharp
import Paper7.BarrierWords

/-! # Paper 7, §§4.3, 11 and 12. Compression radii and restriction to rooted types

The word witnessing a distance bound need not initially be chosen Borelly.
The products of all the allowed words form a finite set.
-/

noncomputable section
open Set Function Classical
open Paper7.Threshold
open Paper7.Arrays.Example (Γ T)
namespace Paper7.TreeGame
variable {n d : ℕ} {Y : Type} [MulAction (Γ n) Y] [MeasurableSpace Y]

def Within (n : ℕ) {Y : Type} [MulAction (Γ n) Y] [MeasurableSpace Y] (d : ℕ) (f : Y → Y) :=
  Measurable f ∧ Injective f ∧ (∀ x, ∃ g : Γ n, g • x ∉ range f) ∧
  ∀ x, ∃ w : List (Palette n), w.length ≤ d ∧ (w.map generator).prod • x = f x

def least (n : ℕ) (Y : Type) [MulAction (Γ n) Y] [MeasurableSpace Y] : ℕ∞ :=
  ⨅ i : {d : ℕ // ∃ f : Y → Y, Within n d f}, (i.val : ℕ∞)

def products (n d : ℕ) : Finset (Γ n) :=
  ((List.finite_length_le (Palette n) d).image (fun w => (w.map generator).prod)).toFinset

theorem Within.moves {f : Y → Y} (h : Within n d f) (x : Y) :
    ∃ g ∈ products n d, g • x = f x := by
  obtain ⟨w,hw,he⟩ := h.2.2.2 x
  exact ⟨_,by rw [products,Set.Finite.mem_toFinset]; exact ⟨w,hw,rfl⟩,he⟩

theorem restrict_compression [NeZero n] {f : T n → T n} (h : Within n d f) :
    ∃ F : X n → X n, Within n d F ∧ (∀ x, phi (F x) = f (phi x)) ∧
      range F = phi ⁻¹' range f := by
  let := Arrays.Example.countable n
  obtain ⟨w,_,hm,hp,he⟩ := Lists.first_move
    (fun g => (continuous_const_smul g).measurable) h.1 (S := products n d) h.moves
  let F (x : X n) := w (phi x) • x
  have ok (x) : phi (F x) = f (phi x) := (phi_equivariant _ _).trans (he (phi x))
  have rp : range F = phi ⁻¹' range f := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨phi z,(ok z).symm⟩
    · rintro ⟨y,hy⟩
      have a : phi ((w y)⁻¹ • x) = y := by
        rw [phi_equivariant,← hy,← he y,inv_smul_smul]
      refine ⟨(w y)⁻¹ • x,?_⟩
      unfold F
      rw [a,smul_inv_smul]
  refine ⟨F,⟨?_,?_,?_,?_⟩,ok,rp⟩
  · intro S hs
    have e : F ⁻¹' S = ⋃ g : Γ n, phi ⁻¹' {y | w y = g} ∩ (fun x => g • x) ⁻¹' S := by
      ext x
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
      exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩
    rw [e]
    exact MeasurableSet.iUnion fun g => ((hm g).preimage phi_continuous.measurable).inter
      ((continuous_const_smul g).measurable hs)
  · intro a b e
    have eq := h.2.1 ((ok a).symm.trans ((congrArg phi e).trans (ok b)))
    unfold F at e
    rw [eq] at e
    exact MulAction.injective _ e
  · intro x
    obtain ⟨g,hg⟩ := h.2.2.1 (phi x)
    exact ⟨g,by rw [rp,mem_preimage,phi_equivariant]; exact hg⟩
  · intro x
    have ha := hp (phi x)
    rw [products,Set.Finite.mem_toFinset] at ha
    obtain ⟨u,hu,eu⟩ := ha
    exact ⟨u,hu,congrArg (fun g => g • x) eu⟩

/-- §4.3, first inequality, with the empty infimum interpreted as infinity. -/
theorem radius_le [NeZero n] : least n (X n) ≤ least n (T n) := by
  apply le_iInf
  rintro ⟨r,f,h⟩
  obtain ⟨F,hF,_⟩ := restrict_compression h
  exact iInf_le (fun i : {d : ℕ // ∃ f : X n → X n, Within n d f} => (i.val : ℕ∞))
    ⟨r,F,hF⟩

/-- Although this does not give density on all arrays, it does prove density
of the destinations in the entire embedded subspace. -/
theorem dense_on_embedding (hn : 2 ≤ n) {f : T n → T n} (h : Within n d f) :
    Dense (phi ⁻¹' range f) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨F,hF,_,e⟩ := restrict_compression h
  rw [← e]
  exact dense_image_of_moves hn F hF.1 hF.2.1 _ hF.moves

open Paper7.Barrier

def move (n : ℕ) {Z : Type} [MulAction (Γ n) Z] (i : Palette n) (x : Z) := generator i • x

omit [MeasurableSpace Y] in
theorem fold_move (x : Y) (w : List (Palette n)) :
    w.foldr (move n) x = (w.map generator).prod • x := by
  induction w with
  | nil => simp
  | cons i w ih => simp only [List.foldr_cons,ih,List.map_cons,List.prod_cons,mul_smul,move]

theorem Within.complete {f : Y → Y} (h : Within n d f) : Complete (move n) (range f)ᶜ := by
  intro x
  obtain ⟨g,hg⟩ := h.2.2.1 x
  obtain ⟨w,e⟩ := as_word g
  exact ⟨w,by rw [fold_move,e]; exact hg⟩

/-- Once the walk theorem holds on rooted types, it holds with the very
same additive constant for an array compression and its restriction. -/
theorem array_transfer [NeZero n] {f : T n → T n} (h : Within n d f)
    (tree : ∀ (F : X n → X n) (a : Within n d F), ∃ K, Tracks (move n) a.complete.dist K) :
    ∃ K, Tracks (move n) h.complete.dist K := by
  obtain ⟨F,hF,_,e⟩ := restrict_compression h
  obtain ⟨K,t⟩ := tree F hF
  have eq (i : Palette n) (x : X n) : phi (move n i x) = move n i (phi x) :=
    phi_equivariant _ _
  have er : (range F)ᶜ = phi ⁻¹' (range f)ᶜ := by rw [e]; rfl
  exact ⟨K,t.map phi eq (hF.complete.dist_map h.complete phi eq er)⟩

/-- §13.1. The omission set avoids an entire ball of the prescribed
radius at each member of a dense set of centers. -/
theorem dense_balls (hn : 2 ≤ n) (f : X n → X n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (step : ∀ x, ∃ g ∈ S, g • x = f x) (r : ℕ) :
    Dense {x | ∀ g ∈ products n r, g • x ∈ range f} := by
  obtain ⟨w,h,wf,_,he⟩ := Lists.first_move (fun g => (continuous_const_smul g).measurable) hf
    (S := S) step
  have hw : (fun x => w x • x) = f := funext he
  rw [← hw] at hi ⊢
  apply (dense_covered r hn w h wf hi).mono
  intro x hx g hg
  rw [products,Set.Finite.mem_toFinset] at hg
  obtain ⟨u,hu,rfl⟩ := hg
  exact hx u hu

end Paper7.TreeGame
