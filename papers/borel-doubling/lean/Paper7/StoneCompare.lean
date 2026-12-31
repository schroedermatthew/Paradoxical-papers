import Mathlib.Tactic.Positivity
import Paper7.StonePack
import Paper7.Amplification

/-!
# Paper 7, §2.3. Comparison and amplification of relative clopen packings

Only the codes are total. All intermediate images of the tagged subset
remain in the tagged subset. StoneComparison supplies the comparison
implication used by the descent below.
-/

open Function Set Filter
namespace Paper7.Stone
variable {G X : Type} [Group G] [MulAction G X] [TopologicalSpace X]
    {B : Set X} {i j k n m : ℕ}

namespace Pack

/-- Inclusion with the same point and an enlarged set of tags. -/
theorem inclusion (le : i ≤ j) : Pack G B i j := by
  let l : Code G X i j := fun p => (1,p.2.castLE le)
  have hl : IsLocallyConstant l :=
    ((IsLocallyConstant.iff_continuous _).mpr continuous_snd).comp
      (fun t : Fin i => ((1 : G),t.castLE le))
  refine ⟨l,hl,?_,?_⟩
  · intro p hp
    exact ⟨by simpa [dispatch,l] using hp.1,mem_univ _⟩
  · intro p _ q _ e
    have h : (p.1,p.2.castLE le) = (q.1,q.2.castLE le) := by simpa [dispatch,l] using e
    exact Prod.ext (Prod.mk.inj h).1 (Fin.ext (congrArg (fun a => a.2.val) h))

theorem restrict (h : Pack G B i j) (hk : k ≤ i) : Pack G B k j := by
  obtain ⟨l,hl,hm,hi⟩ := h
  let f := fun p : X × Fin k => (p.1,p.2.castLE hk)
  have cf : Continuous f := continuous_fst.prodMk
    ((continuous_of_discreteTopology (f := Fin.castLE hk)).comp continuous_snd)
  have hf : MapsTo f (B ×ˢ univ) (B ×ˢ univ) := fun _ hp => ⟨hp.1,mem_univ _⟩
  have inj : Injective f := fun _ _ e =>
    Prod.ext (Prod.mk.inj e).1 (Fin.ext (congrArg (fun a => a.2.val) e))
  exact ⟨l ∘ f,hl.comp_continuous cf,hm.comp hf,hi.comp inj.injOn hf⟩

/-- Add a fixed zeroth tag. On successor tags the code is unchanged
apart from shifting the output tag. -/
theorem add_one (h : Pack G B i j) : Pack G B (i+1) (j+1) := by
  obtain ⟨l,hl,hm,hi⟩ := h
  have ha : IsLocallyConstant (ClopenEquiv.add l) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨x,a⟩
    have he := (IsLocallyConstant.iff_eventually_eq _).mp
      ((IsLocallyConstant.iff_continuous _).mpr continuous_snd) (x,a)
    revert he
    induction a using Fin.cases with
    | zero =>
      intro he
      filter_upwards [he] with p hp
      change p.2 = 0 at hp
      simp [ClopenEquiv.add,hp]
    | succ a =>
      intro he
      have hh := (IsLocallyConstant.iff_eventually_eq _).mp
        (hl.comp_continuous (continuous_fst.prodMk (continuous_const (y := a)))) (x,a.succ)
      filter_upwards [he,hh] with p hp hq
      change p.2 = a.succ at hp
      change l (p.1,a) = l (x,a) at hq
      simp [ClopenEquiv.add,hp,hq]
  refine ⟨_,ha,?_,?_⟩
  · rintro ⟨x,a⟩ hx
    refine ⟨?_,mem_univ _⟩
    induction a using Fin.cases with
    | zero => simpa [dispatch,ClopenEquiv.add] using hx.1
    | succ a =>
      have hb := hm (x := (x,a)) ⟨hx.1,mem_univ _⟩
      simpa [dispatch,ClopenEquiv.add] using hb.1
  · rintro ⟨x,a⟩ hx ⟨y,b⟩ hy e
    induction a using Fin.cases <;> induction b using Fin.cases <;>
      simp [dispatch,ClopenEquiv.add] at e ⊢
    · exact e
    · exact (Fin.succ_ne_zero _ e.2.symm).elim
    · rename_i a b
      have eq : (x,a) = (y,b) :=
        hi ⟨hx.1,mem_univ _⟩ ⟨hy.1,mem_univ _⟩ (Prod.ext e.1 e.2)
      exact Prod.mk.inj eq

variable [ContinuousConstSMul G X]

theorem trans (h : Pack G B i j) (h' : Pack G B j k) : Pack G B i k := by
  obtain ⟨l,hl,ml,il⟩ := h
  obtain ⟨r,hr,mr,ir⟩ := h'
  let f : Code G X i k := fun p => ((r (dispatch l p)).1 * (l p).1,(r (dispatch l p)).2)
  have hf : IsLocallyConstant f := (hl.prodMk
    (hr.comp_continuous (ClopenEquiv.continuous_dispatch hl))).comp
      fun u => (u.2.1 * u.1.1,u.2.2)
  have eq : dispatch f = dispatch r ∘ dispatch l := by
    funext p
    simp [dispatch,f,mul_smul]
  refine ⟨f,hf,?_⟩
  rw [eq]
  exact ⟨mr.comp ml,ir.comp il ml⟩

/-- Repeatedly add one unchanged copy and absorb it. -/
theorem absorb (h : Pack G B (n+1) n) (hm : n ≤ m) : Pack G B m n := by
  induction m, hm using Nat.le_induction with
  | base => exact inclusion le_rfl
  | succ m _ ih => exact ih.add_one.trans h

end Pack

/-- Apply the comparison implication once per power, preserving the
remaining factor of two on the input side. -/
theorem descend (compare : ∀ i j : ℕ, 1 ≤ j → Pack G B (3*i) (2*j) → Pack G B i j)
    (k : ℕ) (h : Pack G B (3^k*2) (2^k)) : Pack G B 2 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_assoc] at h
    exact ih (compare _ _ (show 0 < 2^k by positivity) h)

variable [ContinuousConstSMul G X]

/-- The comparison step of Proposition 1. No invariance of B is needed. -/
theorem amplify (h : Pack G B (n+1) n) (hn : 1 ≤ n)
    (compare : ∀ i j : ℕ, 1 ≤ j → Pack G B (3*i) (2*j) → Pack G B i j)
    (hm : 2 ≤ m) : Pack G B m 1 := by
  let k := n - 1
  have le : n ≤ 2^k := by
    have : k < 2^k := Nat.lt_two_pow_self
    omega
  have many : n ≤ 3^k*2 := by
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
    omega
  have first := (h.absorb many).trans (Pack.inclusion le)
  have double := descend compare k first
  exact double.absorb (by omega)

end Paper7.Stone
