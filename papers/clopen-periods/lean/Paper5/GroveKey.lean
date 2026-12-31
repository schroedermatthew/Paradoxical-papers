import Paper5.GrovePalette
import Paper5.GroveCore

/-!
# Choosing one normalized tuple even when the action is not free

Each orientation carries a pair of labels. First record the normalized
tuple itself. Only equal normalized tuples need be distinguished by a
color of the base point. Their relative motion preserves a nonempty
finite set, so is of finite order.
-/

noncomputable section
namespace Paper5.Grove.Family.Window
open Classical Finset

variable {Γ X ι : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
local notation "W" => V Γ ι
variable {T D : Finset (V Γ ι)}

def shift (g : Γ) (T : Finset W) := T.image (g • ·)

theorem shift_card (g : Γ) (T : Finset W) : (shift g T).card = T.card :=
  Finset.card_image_of_injective _ (MulAction.injective g)

def locations (T : Finset W) := T.image V.pos

omit [Group Γ] in
theorem loc {v : W} (h : v ∈ T) : v.pos ∈ locations T := Finset.mem_image_of_mem _ h


theorem shift_mul (g h : Γ) (T : Finset W) :
    shift g (shift h T) = shift (g*h) T := by
  simp [shift,image_image,mul_smul,Function.comp_def]

theorem undo (g : Γ) (T : Finset W) : shift g⁻¹ (shift g T) = T := by
  simp [shift,image_image,Function.comp_def]

theorem fin_motion {p q : Γ} (hp : p ∈ locations T)
    (e : shift p⁻¹ T = shift q⁻¹ T) : IsOfFinOrder (q*p⁻¹) := by
  have he : shift (q*p⁻¹) T = T := by
    rw [← shift_mul,e,shift_mul,mul_inv_cancel]
    simp [shift]
  obtain ⟨v,hv,_⟩ := mem_image.mp hp
  let g := q*p⁻¹
  have stay (n : ℕ) : g^n • v ∈ T := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',mul_smul]
      have t : g • g^n • v ∈ shift g T := mem_image_of_mem _ ih
      rw [show shift g T = T from he] at t
      exact t
  let f : ℕ → T := fun n => ⟨_,stay n⟩
  have no : ¬Function.Injective f := fun e => by
    have : Finite ℕ := Finite.of_injective f e
    exact not_finite ℕ
  unfold Function.Injective at no
  push Not at no
  obtain ⟨m,n,eq,ne⟩ := no
  have fin (a b : ℕ) (lt : a < b) (h : f a = f b) : IsOfFinOrder g := by
    have heq := congrArg (fun y : T => y.val.pos) h
    change g^a * v.pos = g^b * v.pos at heq
    have hp := mul_right_cancel heq
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨b-a,by omega,?_⟩
    exact mul_right_cancel (show g^(b-a) * g^a = 1 * g^a by
      rw [← pow_add,Nat.sub_add_cancel lt.le,hp,one_mul])
  rcases lt_or_gt_of_ne ne with h|h
  · exact fin _ _ h eq
  exact fin _ _ h eq.symm

variable [CompactSpace X] [TotallySeparatedSpace X] [ContinuousConstSMul Γ X]

theorem key (hf : ∀ (g : Γ) (x : X), IsOfFinOrder g → g • x = x → g = 1) (D : Finset W) :
    ∃ c : Finset W → C(X,ℕ), ∀ T ⊆ D, ∀ x : X,
      Set.InjOn (fun p : Γ => c (shift p⁻¹ T) (p⁻¹ • x)) (locations T) := by
  obtain ⟨a,ha⟩ := palette hf (locations D)
  let I := (((locations D) ×ˢ D).image fun u => u.1⁻¹ • u.2).powerset
  let e := Fintype.equivFin I
  let code (T : Finset W) := if h : T ∈ I then (e ⟨T,h⟩).val else 0
  have inj {U V : Finset W} (hu : U ∈ I) (hv : V ∈ I) (eq : code U = code V) : U = V := by
    unfold code at eq
    rw [dite_eq_left hu,dite_eq_left hv] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  refine ⟨fun T => ⟨fun x => Nat.pair (code T) (a x),
    (show Continuous (Nat.pair (code T)) from continuous_of_discreteTopology).comp a.continuous⟩,
    fun T sub x p hp q hq eq => ?_⟩
  have hd : locations T ⊆ locations D := image_mono _ sub
  have mem (g) (hg : g ∈ locations T) : shift g⁻¹ T ∈ I := by
    apply mem_powerset.mpr
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨(g,w),mem_product.mpr ⟨hd hg,sub hw⟩,rfl⟩
  obtain ⟨et,ex⟩ := Nat.pair_eq_pair.mp eq
  exact ha x p (hd hp) q (hd hq) (fin_motion hp (inj (mem p hp) (mem q hq) et)) ex

end Paper5.Grove.Family.Window
