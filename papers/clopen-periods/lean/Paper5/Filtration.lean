import Paper5.Layers
import Paper5.Charges

/-!
# The filtration of functions on a space of ends (§6)

The base projection and clopen edge tests separate points. Compactness
gives a finite list of tests controlling a function. Products of the
tests and their complements interpolate on that finite list, integrally.
-/

noncomputable section
namespace Paper5.Forest
open Classical TopologicalSpace
variable {S Z E : Type*} [TopologicalSpace S] [TopologicalSpace Z]

def baseMap (π : C(Z,S)) : C(S,ℤ) →+ C(Z,ℤ) where
  toFun f := f.comp π
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev Key (S E : Type*) [TopologicalSpace S] := Clopens S ⊕ E

variable (π : C(Z,S)) (p : E → Clopens Z)

def test : Key S E → C(Z,ℤ)
  | .inl U => (charFn U).comp π
  | .inr i => charFn (p i)

theorem binary (i : Key S E) (x : Z) : test π p i x = 0 ∨ test π p i x = 1 := by
  cases i <;> simp only [test,ContinuousMap.comp_apply,charFn_apply] <;> split <;> simp

/-- Including multiplication by a clopen base indicator does not
increase the number of edge factors. -/
def stage : ℕ → AddSubgroup C(Z,ℤ)
  | 0 => (baseMap π).range
  | n+1 => let H := stage n
           H ⊔ AddSubgroup.closure {a | ∃ f ∈ H, ∃ i, a = f * test π p i}

theorem stage_mono : Monotone (stage π p) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [stage]
  exact le_sup_left

theorem extend_product {n : ℕ} {f : C(Z,ℤ)} (h : f ∈ stage π p n) (i : Key S E) :
    f * test π p i ∈ stage π p (n+1) := by
  rw [stage]
  exact le_sup_right (b := AddSubgroup.closure _) (AddSubgroup.subset_closure ⟨f,h,i,rfl⟩)

theorem indicator (s : Finset (Key S E)) (y : Z) :
    ∃ f ∈ stage π p s.card, ∀ x : Z, f x = if ∀ i ∈ s, test π p i x = test π p i y
      then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,?_,by simp⟩
    rw [Finset.card_empty,stage]
    exact ⟨1,rfl⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,eq⟩ := ih
    rw [Finset.card_insert_of_notMem hi]
    have h := extend_product π p hf i
    rcases binary π p i y with hy|hy
    · refine ⟨f - f * test π p i,(stage π p _).sub_mem
        (stage_mono π p (Nat.le_succ _) hf) h,fun x => ?_⟩
      rcases binary π p i x with hx|hx <;> simp [eq,hx,hy]
    · refine ⟨_,h,fun x => ?_⟩
      rcases binary π p i x with hx|hx <;> simp [eq,hx,hy]

variable [CompactSpace Z] [TotallySeparatedSpace S]

theorem controls (sep : ∀ x y, π x = π y → (∀ i, x ∈ p i ↔ y ∈ p i) → x = y)
    (f : C(Z,ℤ)) : ∃ s : Finset (Key S E), ∀ x y : Z,
      (∀ i ∈ s, test π p i x = test π p i y) → f x = f y := by
  let D (g : C(Z,ℤ)) := {v : Z × Z | g v.1 ≠ g v.2}
  have closed : IsClosed (D f) :=
    ((isOpen_discrete {v : ℤ × ℤ | v.1 = v.2}).preimage
      ((f.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd))).isClosed_compl
  have h : D f ⊆ ⋃ i, D (test π p i) := by
    rintro ⟨x,y⟩ he
    by_contra bad
    have ht (i : Key S E) : test π p i x = test π p i y :=
      by_contra fun ne => bad (Set.mem_iUnion.mpr ⟨i,ne⟩)
    apply he
    apply congrArg f
    apply sep
    · by_contra ne
      obtain ⟨U,hu,hx,hy⟩ := exists_isClopen_of_totally_separated ne
      have e := ht (.inl ⟨U,hu⟩)
      simp [test,charFn_apply,hx] at e
      exact hy e
    · intro i
      have e := ht (.inr i)
      by_cases hx : x ∈ p i <;> by_cases hy : y ∈ p i <;>
        simp_all only [test,charFn_apply,ite_true,ite_false,one_ne_zero,zero_ne_one,
          iff_self]
  obtain ⟨s,hs⟩ := closed.isCompact.elim_finite_subcover (fun i => D (test π p i))
    (fun i => isOpen_ne_fun ((test π p i).continuous.comp continuous_fst)
      ((test π p i).continuous.comp continuous_snd)) h
  refine ⟨s,fun x y e => by_contra fun ne => ?_⟩
  obtain ⟨i,hi,hne⟩ := Set.mem_iUnion₂.mp (hs (show (x,y) ∈ D f from ne))
  exact hne (e i hi)

theorem exhaustive (sep : ∀ x y, π x = π y → (∀ i, x ∈ p i ↔ y ∈ p i) → x = y)
    (f : C(Z,ℤ)) : ∃ n, f ∈ stage π p n := by
  obtain ⟨s,hs⟩ := controls π p sep f
  let code (x : Z) (i : s) := test π p i.val x
  have hc : Continuous code := continuous_pi fun _ => (test _ _ _).continuous
  let R := Set.range code
  let _ : Fintype R := (isCompact_range hc).finite_of_discrete.fintype
  choose y hy using fun b : R => b.property
  choose g hg eg using fun b : R => indicator π p s (y b)
  have eq : f = ∑ b : R, f (y b) • g b := by
    ext x
    let z : R := ⟨code x,x,rfl⟩
    have eqz (i : Key S E) (hi : i ∈ s) : test π p i x = test π p i (y z) :=
      (congrFun (hy z) ⟨i,hi⟩).symm
    rw [sum_apply, Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · rw [smul_apply, eg, ite_eq_left eqz, zsmul_eq_mul,mul_one]
      exact hs x _ eqz
    · intro b _ ne
      have no : ¬∀ i ∈ s, test π p i x = test π p i (y b) := fun h =>
        ne (Subtype.ext ((hy b).symm.trans (funext fun i => (h i i.property).symm)))
      rw [smul_apply,eg,ite_eq_right no,smul_zero]
  refine ⟨s.card,?_⟩
  rw [eq]
  exact AddSubgroup.sum_mem _ fun i _ => (stage π p _).zsmul_mem (hg _) _

end Paper5.Forest
