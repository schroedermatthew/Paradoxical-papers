-- Adapted for Paper 2 and Lean 4.37.1 from Sven Manthe's BorelDet. See PORT.md and LICENSE.
import BorelDet.Tree.len_tree_hom

namespace Descriptive.Tree
open CategoryTheory

noncomputable section
variable {S T U : Trees} {k m n : ℕ}

/-- Remove all nodes of a tree beyond level k -/
@[simps! obj_fst] def res (k : ℕ) : Trees ⥤ Trees where
  obj S := @id Trees ⟨S.1, {
    val := {x | x ∈ S.2 ∧ x.length ≤ k}
    property := by as_aux_lemma =>
      intro x a ⟨h1, h2⟩; use mem_of_append h1
      simp_rw [List.length_append, List.length_singleton] at h2; omega }⟩
  map f := {
    toFun := fun x ↦ ⟨(f ⟨x.val, x.prop.1⟩).val, by
      constructor <;> simp only [SetLike.coe_mem, LenHom.h_length_simp, x.prop.2]⟩
    monotone' := fun _ _ h ↦ f.monotone' h
    h_length := by simp_rw [LenHom.h_length_simp, implies_true]
  }
  map_id _ := rfl
  map_comp _ _ := rfl

@[ext] lemma res_ext (x y : (res k).obj S) (h : x.val = y.val) : x = y := Subtype.ext h
@[simp] lemma mem_res_obj (x : List T.1) :
  Membership.mem (γ := tree T.1) ((Tree.res k).obj T).2 x ↔ x ∈ T.2 ∧ x.length ≤ k :=
  Iff.rfl
/-- Remove all nodes of a tree not on level exactly k -/
@[simps map] def resEq (k : ℕ) : Trees ⥤ Type* where
  obj := fun S ↦ {x | x ∈ S.2 ∧ x.length = k}
  map := fun f ↦ ↾fun x ↦ ⟨(f ⟨x.val, x.prop.1⟩).val, by simp [x.prop.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl
@[ext] lemma resEq_ext (x y : (resEq k).obj S) (h : x.val = y.val) : x = y := Subtype.ext h
@[simp] lemma res_mem (x : (res k).obj S) : x.val ∈ S.2 := x.prop.1
@[simps] def res.val' (x : (res k).obj S) : S := ⟨_, res_mem x⟩
lemma res.ext_val' {x y : (res k).obj S} (h : res.val' x = res.val' y) : x = y := by
  apply_fun Subtype.val at h; ext1; exact h
@[simp] lemma res_val (f : S ⟶ T) (k : ℕ) x :
  ((res k).map f x).val = (f (res.val' x)).val := rfl
@[simp] lemma res_val'_val (x : S) h :
  res.val' (k := k) (Subtype.mk (α := no_index _) x.val h) = x := by rfl
@[simp] lemma res_len_le (x : (res k).obj S) : x.val.length (α := S.1) ≤ k := x.prop.2

@[simp] lemma resEq_mem (x : (resEq k).obj S) : x.val ∈ S.2 := x.prop.1
@[simps] def resEq.val' (x : (resEq k).obj S) : S := ⟨_, resEq_mem x⟩
lemma resEq.ext_val' {x y : (resEq k).obj S} (h : resEq.val' x = resEq.val' y) : x = y := by
  apply_fun Subtype.val at h; ext1; exact h
lemma resEq_val (f : S ⟶ T) (k : ℕ) x :
  ((resEq k).map f x).val = (f (resEq.val' x)).val := rfl
@[simp] lemma resEq_val'_val (x : S) h :
  resEq.val' (k := k) (Subtype.mk (α := no_index _) x.val h) = x := by rfl
@[simp] lemma resEq_len (k : ℕ) (x : (resEq k).obj T) :
  x.val.length (α := no_index _) = k := x.prop.2

/-- A morphism is k-fixing if it is a bijection on the first k levels -/
class Fixing (k : outParam ℕ) (f : S ⟶ T) : Prop where prop : IsIso ((res k).map f)
instance (f : S ⟶ T) [h : Fixing k f] : IsIso ((res k).map f) := h.prop
/-- Whether a morphism is a bijection on level k -/
class FixingEq (k : outParam ℕ) (f : S ⟶ T) : Prop where prop : IsIso ((resEq k).map f)
instance (f : S ⟶ T) [h : FixingEq k f] : IsIso ((resEq k).map f) := h.prop
lemma fixing_iff_forget_isIso k (f : S ⟶ T) :
  Fixing k f ↔ IsIso ((res k ⋙ forget Trees).map f) := by
  constructor
  · intro _; exact Functor.map_isIso (forget Trees) ((res k).map f)
  · intro h; rw [Functor.comp_map] at h; constructor; apply isIso_of_reflects_iso _ (forget Trees)
lemma Fixing.bijective {k} {f : S ⟶ T} (h : Fixing k f) :
  Function.Bijective ((res k).map f) := by
  rw [fixing_iff_forget_isIso] at h; exact (isIso_iff_bijective _).mp h
lemma fixing_iff_fixingEq k (f : S ⟶ T) :
  Fixing k f ↔ ∀ n ≤ k, FixingEq n f := by
  constructor
  · intro h n hn
    refine ⟨(isIso_iff_bijective _).mpr ⟨?_,?_⟩⟩
    · intro x y he
      let a : (res k).obj S := ⟨x.val,x.prop.1,x.prop.2.le.trans hn⟩
      let b : (res k).obj S := ⟨y.val,y.prop.1,y.prop.2.le.trans hn⟩
      have e : (res k).map f a = (res k).map f b := Subtype.ext (by have H := congrArg Subtype.val he; exact H)
      exact Subtype.ext (by have H := congrArg Subtype.val (h.bijective.1 e); exact H)
    · intro y
      let b : (res k).obj T := ⟨y.val,y.prop.1,y.prop.2.le.trans hn⟩
      obtain ⟨a,ha⟩ := h.bijective.2 b
      have hl : a.val.length = n := by
        apply Eq.trans _ y.prop.2
        have := congrArg (fun z : (res k).obj T => z.val.length) ha
        exact (((res k).map f).h_length a).symm.trans this
      exact ⟨⟨a.val,a.prop.1,hl⟩,Subtype.ext (by have H := congrArg Subtype.val ha; exact H)⟩
  · intro h
    have bij (n) (hn : n ≤ k) := (isIso_iff_bijective ((resEq n).map f)).mp (h n hn).prop
    rw [fixing_iff_forget_isIso,isIso_iff_bijective]
    change Function.Bijective ((res k).map f)
    constructor
    · intro x y he
      have hl : x.val.length = y.val.length := by
        simpa only [LenHom.h_length_simp] using
          congrArg (fun z : (res k).obj T => z.val.length) he
      let a : (resEq x.val.length).obj S := ⟨x.val,x.prop.1,rfl⟩
      let b : (resEq x.val.length).obj S := ⟨y.val,y.prop.1,hl.symm⟩
      have e : (resEq x.val.length).map f a = (resEq x.val.length).map f b :=
        Subtype.ext (by have H := congrArg Subtype.val he; exact H)
      exact Subtype.ext (by have H := congrArg Subtype.val ((bij _ x.prop.2).1 e); exact H)
    · intro y
      let b : (resEq y.val.length).obj T := ⟨y.val,y.prop.1,rfl⟩
      obtain ⟨a,ha⟩ := (bij _ y.prop.2).2 b
      exact ⟨⟨a.val,a.prop.1,a.prop.2.le.trans y.prop.2⟩,Subtype.ext (by have H := congrArg Subtype.val ha; exact H)⟩
lemma Fixing.mon {f : S ⟶ T} (h : Fixing k f) (hn : n ≤ k) :
  Fixing n f := by rw [fixing_iff_fixingEq] at *; intro m _; apply h m; omega
lemma fixing_iso {f : S ⟶ T} [IsIso f] {k : ℕ} : Fixing k f := by constructor; infer_instance
instance fixing_comp {f : S ⟶ T} {g : T ⟶ U} [h : Fixing k f] [h' : Fixing k g] :
  Fixing k (f ≫ g) := by constructor; rw [Functor.map_comp]; infer_instance

attribute [simp_lengths] res.val'_coe resEq.val'_coe res_len_le resEq_len
macro "synth_fixing" : tactic => `(tactic | first | done |
  simp (config := {failIfUnchanged := false}) only [simp_fixing, simp_lengths] at * <;>
    (try exact fixing_iso) <;>
    (apply Fixing.mon inferInstance;
      simp (config := {failIfUnchanged := false}) only [simp_fixing, simp_lengths] <;> omega))
instance fixingEq_of_fixing {f : S ⟶ T} [h : Fixing k f] : FixingEq k f :=
  (fixing_iff_fixingEq k f).mp h k le_rfl

variable {S T U : Trees} (f : S ⟶ T) (g : T ⟶ U)
lemma Fixing.inj (x y : S) (ht : Fixing x.val.length f := by as_aux_lemma => synth_fixing)
  (he : f x = f y) : x = y := by
  have hl : x.val.length = y.val.length := by
    apply_fun (List.length ∘ Subtype.val) at he; simpa using he
  have he' : (res x.val.length).map f ⟨x.val, x.prop, le_rfl⟩
    = (res x.val.length).map f ⟨y.val, y.prop, hl.ge⟩ := by
    ext1; apply_fun Subtype.val at he; exact he
  ext1; replace he' := ht.bijective.1 he'; apply_fun Subtype.val at he'; exact he'
def pInv (y : T) (h : Fixing y.val.length f := by as_aux_lemma => synth_fixing) : S :=
  let x := inv ((res y.val.length).map f) ⟨y.val, y.prop, le_rfl⟩; res.val' x
@[simp, simp_lengths] lemma h_length_pInv (y : T) (h : Fixing y.val.length f) :
  (pInv f y h).val.length (α := no_index _) = y.val.length (α := no_index _) :=
  by exact (inv ((res y.val.length).map f)).h_length ⟨y.val, y.prop, le_rfl⟩
@[simp] lemma cancel_pInv_left (x : S) (h : Fixing (f x).val.length f) :
  pInv f (f x) h = x := by
  ext1; show ((inv ((res (f x).val.length).map f))
    ((res (f x).val.length).map f ⟨x.val, x.prop, by simp⟩)).val = _
  rw [cancel_inv_left]
@[simp] lemma cancel_pInv_right (y : T) (h : Fixing y.val.length f) :
  f (pInv f y h) = y := by
  ext1; show ((res y.val.length).map f (inv ((res y.val.length).map f) _)).val = _
  rw [cancel_inv_right]
@[simp] lemma pInv_id (x : S) : pInv (𝟙 S) x = x := by simp [pInv]; rfl
@[simp] lemma pInv_comp y (hg : Fixing y.val.length g := by as_aux_lemma => synth_fixing)
  (hf : Fixing y.val.length f := by as_aux_lemma => synth_fixing) :
  pInv (f ≫ g) y = pInv f (pInv g y hg) := by
  apply Fixing.inj f _; apply Fixing.inj g _
  show (f ≫ g) _ = _; simp_rw [cancel_pInv_right]
lemma pInv_comp' y (hg : Fixing y.val.length g) (hf : Fixing (pInv g y hg).val.length f) :
  pInv (f ≫ g) y = pInv f (pInv g y hg) hf := pInv_comp f g y
lemma take_apply_pInv x (h : Fixing x.val.length f) :
  pInv f (take n x) = take n (pInv f x h) := by
  apply Fixing.inj f _; simp [take_apply]
lemma take_apply_pInv_val x (h : Fixing x.val.length f) :
  (pInv f (take n x)).val = (pInv f x h).val.take n :=
  congr_arg Subtype.val (take_apply_pInv f x h)
@[simp] lemma inv_val'_eq_pInv x (h : Fixing k f := by as_aux_lemma => synth_fixing) :
  res.val' (inv ((res k).map f) x) = pInv f (res.val' x) := by
  apply Fixing.inj f _; ext1; show ((res k).map f _).val = _; simp
@[simp] lemma inv_val'_eq_pInv' x (h : Fixing k f := by as_aux_lemma => synth_fixing) :
  resEq.val' (inv ((resEq k).map f) x) = pInv f (resEq.val' x) := by
  apply Fixing.inj f _; ext1; show ((resEq k).map f _).val = _; rw [cancel_inv_right_types,cancel_pInv_right]; rfl
@[simp] lemma inv_val_eq_pInv_val x (h : Fixing k f := by as_aux_lemma => synth_fixing) :
  (inv ((res k).map f) x).val = (pInv f (res.val' x)).val :=
  congr_arg Subtype.val (inv_val'_eq_pInv f x)
@[simp] lemma inv_val_eq_pInv_val' x (h : Fixing k f := by as_aux_lemma => synth_fixing) :
  (inv ((resEq k).map f) x).val = (pInv f (resEq.val' x)).val :=
  congr_arg Subtype.val (inv_val'_eq_pInv' f x)
end
end Descriptive.Tree
