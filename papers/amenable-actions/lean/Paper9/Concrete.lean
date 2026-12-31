import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.RootsOfUnity.Complex
import Paper9.PrimaryDefs

/-! The concrete Prüfer group is the p-primary component of the complex
unit circle. The primitive roots at consecutive levels are compatible
under the pth power map. -/

noncomputable section
namespace Paper9

abbrev Pruefer (p : ℕ) : Type := ↥(CommGroup.primaryComponent Circle p)

namespace Pruefer

variable {p : ℕ} (hp : p.Prime)

private def root (p n : ℕ) : Circle := Circle.exp (2 * Real.pi / (p:ℝ)^(n+1))

private lemma root_val (p n : ℕ) :
    (root p n : ℂ) = Complex.exp (2 * Real.pi * Complex.I / ↑(p^(n+1))) := by
  rw [root, Circle.coe_exp]
  push_cast
  congr 1
  ring

include hp

private lemma primitive (n : ℕ) : IsPrimitiveRoot (root p n : ℂ) (p^(n+1)) := by
  rw [root_val]
  exact Complex.isPrimitiveRoot_exp _ (pow_ne_zero _ hp.ne_zero)

def generator (n : ℕ) : Pruefer p :=
  ⟨root p n, CommGroup.mem_primaryComponent.mpr ⟨n+1, Circle.ext (by
    rw [Circle.coe_pow, Circle.coe_one]
    exact (primitive hp n).pow_eq_one)⟩⟩

lemma order (n : ℕ) : orderOf (generator hp n) = p^(n+1) := by
  let f := Circle.coeHom.comp (CommGroup.primaryComponent Circle p).subtype
  rw [← orderOf_injective f (Circle.coe_injective.comp Subtype.val_injective)]
  exact (primitive hp n).eq_orderOf.symm

lemma compatible (n : ℕ) : (generator hp (n+1))^p = generator hp n := by
  apply Subtype.ext
  apply Circle.ext
  rw [Subgroup.coe_pow, Circle.coe_pow]
  change (root p (n+1) : ℂ)^p = (root p n : ℂ)
  rw [root_val, root_val, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  have h : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [pow_succ _ (n+1)]
  field_simp

lemma covers (x : Pruefer p) : ∃ n, x ∈ Subgroup.zpowers (generator hp n) := by
  obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.mp x.property
  have h : (x.val : ℂ)^(p^(k+1)) = 1 := by
    rw [← Circle.coe_pow, pow_succ, pow_mul, hk, one_pow, Circle.coe_one]
  have : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨i,_,hi⟩ := (primitive hp k).eq_pow_of_pow_eq_one h
  refine ⟨k, Subgroup.mem_zpowers_iff.mpr ⟨(i:ℤ), ?_⟩⟩
  rw [zpow_natCast]
  exact Subtype.ext (Circle.ext (by rw [Subgroup.coe_pow, Circle.coe_pow]; exact hi))

end Pruefer

theorem isPruefer {p : ℕ} (hp : p.Prime) : IsPruefer (Pruefer p) :=
  ⟨p,hp,Pruefer.generator hp,Pruefer.order hp,Pruefer.compatible hp,Pruefer.covers hp⟩

variable {A : Type} [CommGroup A]

theorem IsPruefer.countable (h : IsPruefer A) : Countable A := by
  obtain ⟨_,_,u,_,_,cover⟩ := h
  have hs : Function.Surjective (fun k : ℕ × ℤ => (u k.1)^k.2) := by
    intro x
    obtain ⟨n,hn⟩ := cover x
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp hn
    exact ⟨(n,m),hm⟩
  exact hs.countable

theorem IsPruefer.infinite (h : IsPruefer A) : Infinite A := by
  obtain ⟨p,hp,u,ord,_,_⟩ := h
  apply Infinite.of_injective u
  intro i j he
  exact Nat.succ.inj (Nat.pow_right_injective hp.two_le
    ((ord i).symm.trans ((congrArg orderOf he).trans (ord j))))

theorem IsPruefer.product (h : IsPruefer A) : PrueferProduct A :=
  ⟨Unit, inferInstance, fun _ => A, fun _ => inferInstance, fun _ => h,
    ⟨MulEquiv.funUnique Unit A⟩⟩

theorem IsPruefer.central (h : IsPruefer A) : CentralPruefer A := by
  refine ⟨⊤, Subgroup.center_eq_top.ge, inferInstance, Unit, inferInstance,
    fun _ => A, fun _ => inferInstance, fun _ => h, ?_⟩
  exact ⟨(MulEquiv.funUnique Unit A).trans Subgroup.topEquiv.symm⟩

end Paper9
