-- Adapted for Paper 2 and Lean 4.37.1 from Sven Manthe's BorelDet. See PORT.md and LICENSE.
import Mathlib.CategoryTheory.Adjunction.Limits
import BorelDet.Tree.restrict_tree
import BorelDet.Basic.inv_limit_nat

namespace Descriptive.Tree
open Classical CategoryTheory

noncomputable section
variable {A B : Type*} {m k n : ℕ}
/-- Object function of adjoint of `res k` -/
def constTreeObj (k : ℕ) (A : Type*) : tree A where
  val := {x | ∃ m ≤ k, x ∈ Set.range (List.replicate m)}
  property := by
    rintro x a ⟨m, hm, ⟨b, h⟩⟩; rcases m with _ | m
    · simp at h
    · rw [List.replicate_succ'] at h
      exact ⟨m, ⟨by omega, ⟨b, List.append_inj_left' h rfl⟩⟩⟩
@[simp] lemma mem_constTree (a : A) (h : m ≤ k) :
  List.replicate m a ∈ constTreeObj k A := by
  use m; simp [h]
def headD (x : constTreeObj k A) : A := x.prop.choose_spec.2.choose
@[simp] lemma eq_replicate_headD (x : constTreeObj k A) :
  List.replicate x.val.length (headD x) = x := by
  nth_rw 2 [← x.prop.choose_spec.2.choose_spec]
  nth_rw 1 [← x.prop.choose_spec.2.choose_spec]
  symm; apply List.eq_replicate_of_mem; intro _; apply List.eq_of_mem_replicate
lemma headD_nonempty (x : constTreeObj k A) (h : x.val ≠ []) : headD x = x.val.head h := by
  rw [← eq_replicate_headD] at h; rw [← List.head_replicate h]; simp
@[simp] lemma constTree_length (x : constTreeObj k A) : x.val.length ≤ k := by
  obtain ⟨_, ⟨_, h, ⟨_, rfl⟩⟩⟩ := x; simp [h]
@[simp] lemma constTree_zero (x : constTreeObj 0 A) : x.val = [] := by
  apply List.eq_nil_of_length_eq_zero; linarith [constTree_length x]
/-- Adjoint of `res k` -/
def constTree (k : ℕ) : Type* ⥤ Trees where
  obj A := ⟨A, constTreeObj k A⟩
  map f := {
    toFun := fun ⟨x, h⟩ ↦ ⟨List.map f x, by
      obtain ⟨n, hn, ⟨a, rfl⟩⟩ := h
      exact ⟨n, hn, f a, List.map_replicate.symm⟩⟩
    monotone' := fun _ _ h ↦ List.IsPrefix.map _ h
    h_length := by simp
  }
  map_id A := by
    apply LenHom.ext
    funext x
    exact Subtype.ext x.val.map_id
  map_comp {A B C} f g := by
    apply LenHom.ext
    funext x
    exact Subtype.ext (List.map_map (f := f) (g := g) (l := x.val)).symm

@[simp] lemma head_constTree_map {B} (k : ℕ) (f : A ⟶ B)
  {x : constTreeObj k A} (h : x.val ≠ []) :
  List.head (((constTree k).map f) x).val (LenHom.map_ne_nil _ h)
  = f (List.head x.val h) := List.head_map (f := f) (l := x.val) _
def resEq_unit k : 𝟭 _ ⟶ constTree k ⋙ resEq k where
  app _ := ↾(fun a => ⟨List.replicate k a,
    ⟨mem_constTree a le_rfl, List.length_replicate⟩⟩)
  naturality _ _ f := ConcreteCategory.ext_apply fun x ↦ Subtype.ext
    (List.map_replicate (f := f) (a := x) (n := k)).symm

def resEq_counit_comp k T : (constTree k).obj ((resEq k).obj T) ⟶ T where
  toFun := fun x ↦ take x.val.length ⟨(headD x).val, (headD x).prop.1⟩
  monotone' := by
    intro x y h
    change (headD x).val.take x.val.length <+: (headD y).val.take y.val.length
    by_cases hx : x.val = []
    · simp [hx]
    · have h' : headD x = headD y :=
        (headD_nonempty x hx).trans ((List.IsPrefix.head h hx).trans
          (headD_nonempty y _).symm)
      rw [h']
      exact List.take_prefix_take_left (List.IsPrefix.length_le h)
  h_length x := by
    change ((headD x).val.take x.val.length).length = x.val.length
    rw [List.length_take, (headD x).prop.2, min_eq_left (constTree_length x)]

private lemma headD_map {B} (k : ℕ) (f : A ⟶ B) (x : constTreeObj k A) (h : x.val ≠ []) :
    headD ((constTree k).map f x) = f (headD x) :=
  (headD_nonempty _ (LenHom.map_ne_nil _ h)).trans
    ((head_constTree_map k f h).trans (congrArg (fun z => f z) (headD_nonempty x h).symm))

def resEq_counit k : resEq k ⋙ constTree k ⟶ 𝟭 _ where
  app := resEq_counit_comp k
  naturality := by
    intro S T f
    apply ConcreteCategory.ext_apply
    intro x
    apply Subtype.ext
    let g := (constTree k).map ((resEq k).map f)
    change (headD (g x)).val.take (g x).val.length =
      (f (take x.val.length (resEq.val' (headD x)))).val
    rw [LenHom.h_length_simp g x, take_apply_val]
    by_cases hx : x.val = []
    · rw [hx]; rfl
    · rw [headD_map k ((resEq k).map f) x hx]
      rfl

def resEqAdj (k : ℕ) : constTree k ⊣ resEq k where
  unit := resEq_unit k
  counit := resEq_counit k
  left_triangle_components A := by
    apply ConcreteCategory.ext_apply
    intro x
    apply Subtype.ext
    let g := (constTree k).map ((resEq_unit k).app A)
    change (headD (g x)).val.take (g x).val.length = x.val
    rw [LenHom.h_length_simp g x]
    by_cases hx : x.val = []
    · rw [hx]; rfl
    · rw [headD_map k ((resEq_unit k).app A) x hx]
      change (List.replicate k (headD x)).take x.val.length = x.val
      rw [List.take_replicate, min_eq_left (constTree_length x)]
      exact eq_replicate_headD x
  right_triangle_components T := by
    apply ConcreteCategory.ext_apply
    intro x
    apply Subtype.ext
    let z : constTreeObj k ((resEq k).obj T) :=
      ⟨List.replicate k x, mem_constTree x le_rfl⟩
    change (headD z).val.take z.val.length = x.val
    have hz : z.val.length = k := List.length_replicate
    rw [hz]
    by_cases hk : k = 0
    · exact (congrArg (fun n => (headD z).val.take n) hk).trans
        (List.eq_nil_of_length_eq_zero (x.prop.2.trans hk)).symm
    · have hn : z.val ≠ [] := fun he => hk (hz.symm.trans (by rw [he]; rfl))
      have he : headD z = x := (headD_nonempty z hn).trans (List.head_replicate hn)
      rw [he]
      exact List.take_of_length_le x.prop.2.le
instance (k : ℕ) : Functor.IsRightAdjoint (Tree.resEq k) :=
  ⟨Tree.constTree k, ⟨Tree.resEqAdj k⟩⟩
instance (k : ℕ) : Limits.PreservesLimitsOfSize (Tree.resEq k) :=
  (Tree.resEqAdj k).rightAdjoint_preservesLimits

section TreeLimits
variable {J : Type} [Category J] (F : J ⥤ Trees)
/-- Object function of limit functor in `Trees` -/
def limObj : tree (∀ j, (F.obj j).1) where
  val := { x | ∃ (h : ∀ j, x.mapEval j ∈ (F.obj j).2),
    ∀ ⦃i j⦄ (f : i ⟶ j), (F.map f ⟨_, h i⟩).val = x.mapEval j }
  property := by
    intro x a ⟨h1, h2⟩; use fun j ↦ mem_of_append (y := [a j]) (by
      simpa only [List.map_append, List.map_cons, List.map_nil] using h1 j)
    intro _ _ f; specialize h2 f; apply_fun List.take x.length at h2
    simp_rw [List.map_append, List.map_cons, List.map_nil, ← take_apply_val] at h2
    convert h2 <;> simp only [List.length_map, le_refl, List.take_append_of_le_length,
      ← List.map_take, List.take_length, take_coe]
def limCone : Limits.Cone F where
  pt := ⟨_, limObj F⟩
  π := {
    app := fun j ↦ {
      toFun := fun x ↦ ⟨x.val.mapEval j, x.prop.1 j⟩
      monotone' := fun _ _ h ↦ h.map _
      h_length := by simp_rw [List.length_map, implies_true]
    }
    naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ tree_ext (x.prop.2 f).symm
  }
private def zipNode (s : Limits.Cone F) (x : s.pt) : List (∀ j, (F.obj j).1) :=
  List.zipFun (n := x.val.length) (fun j ↦ ((s.π.app j) x).val)
    (fun j ↦ (s.π.app j).h_length x)

private lemma zipNode_eval (s : Limits.Cone F) (x : s.pt) (j : J) :
    (zipNode F s x).mapEval j = ((s.π.app j) x).val :=
  List.mapEval_zip (fun j ↦ ((s.π.app j) x).val) (fun j ↦ (s.π.app j).h_length x)

def isLimit_lift (s : Limits.Cone F) : s.pt ⟶ (limCone F).pt where
  toFun x := ⟨zipNode F s x, by
    have h (j : J) : (zipNode F s x).mapEval j ∈ (F.obj j).2 := by
      rw [zipNode_eval]
      exact ((s.π.app j) x).prop
    refine ⟨h, ?_⟩
    intro i j f
    have hi : (⟨_, h i⟩ : F.obj i) = (s.π.app i) x :=
      Subtype.ext (zipNode_eval F s x i)
    rw [hi, zipNode_eval]
    exact congrArg (fun g : s.pt ⟶ F.obj j => (g x).val) (s.w f)⟩
  monotone' x y h := List.zipFun_mono _ _ _ _ h.length_le (fun j ↦ (s.π.app j).monotone' h)
  h_length x := List.zipFun_len (fun j ↦ ((s.π.app j) x).val) (fun j ↦ (s.π.app j).h_length x)

def isLimit : Limits.IsLimit (limCone F) where
  lift := isLimit_lift F
  fac s j := ConcreteCategory.ext_apply fun x => Subtype.ext (zipNode_eval F s x j)
  uniq := by
    intro s f h
    apply ConcreteCategory.ext_apply
    intro x
    apply Subtype.ext
    apply List.mapEval_joint_epi
    · exact (f.h_length x).trans ((isLimit_lift F s).h_length x).symm
    · intro j
      exact (congrArg (fun g : s.pt ⟶ F.obj j => (g x).val) (h j)).trans
        (zipNode_eval F s x j).symm
end TreeLimits

lemma proj_fixing (F : ℕᵒᵖ ⥤ Trees) (k : ℕ)
  (hF : ∀ n, Tree.Fixing (k + n) (F.map (homOfLE (Nat.le_succ n)).op)) n :
  Fixing (k + n) ((limCone F).π.app (Opposite.op n)) :=
  (fixing_iff_fixingEq (k + n) _).mpr (fun m hm ↦
    ⟨nat_add_initial (Limits.isLimitOfPreserves (resEq m) (isLimit F)) n (fun p hp ↦
      ((fixing_iff_fixingEq (k + n) _).mp (by synth_fixing) m hm).prop) n le_rfl⟩)

end
end Descriptive.Tree
