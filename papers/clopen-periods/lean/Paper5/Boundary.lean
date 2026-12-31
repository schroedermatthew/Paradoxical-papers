import Paper5.Basic
import Paper5.BoundaryTopology
import Paper4.RationalEnds

/-!
# Paper 5, §3.2. Charges on words and the free boundary

Peel off the first letter in the cylinder calculation. The depth-one
rule counts the empty word with weight `1 - r` and just the positive
first letters with weight one. At greater depth each summand is a
shallower calculation on the allowed tails, with zero on the forbidden
first letter. Stability under one refinement gives the integral charge.
-/

namespace Paper5

open Paper4

noncomputable section

namespace Boundary

variable {κ : Type*}

open Classical in
/-- Restrict a function to the first-letter cylinder, extending by zero. -/
def cut (l : κ × Bool) (f : C(Word κ, ℤ)) : C(Word κ, ℤ) :=
  ⟨_, (Word.isClopen_letter 0 (some l)).continuous_indicator f.continuous⟩

open Classical in
theorem cut_apply (l : κ × Bool) (f : C(Word κ, ℤ)) (w : Word κ) :
    cut l f w = if w 0 = some l then f w else 0 := by
  by_cases h : w 0 = some l
  · exact (Set.indicator_of_mem (s := {v : Word κ | v 0 = some l}) h f).trans (ite_eq_left h).symm
  · exact (Set.indicator_of_notMem (s := {v : Word κ | v 0 = some l}) h f).trans (ite_eq_right h).symm

/-- A letter followed by a tail. Forbidden tails contribute zero. -/
def branch (l : κ × Bool) (f : C(Word κ, ℤ)) : C(Word κ, ℤ) :=
  pull (FreeGroup.mk [l]) (cut l f)

theorem first_push (l : κ × Bool) (w : Word κ) :
    Word.push l w 0 = some l ↔ w 0 ≠ some (bar l) := by
  by_cases h : w 0 = some (bar l)
  · rw [Word.push_of_eq h]
    have hr := w.reduced h
    rw [bar_bar] at hr
    exact iff_of_false hr (not_not.mpr h)
  · rw [Word.push_of_ne h]
    exact iff_of_true rfl h

open Classical in
theorem branch_apply (l : κ × Bool) (f : C(Word κ, ℤ)) (w : Word κ) :
    branch l f w = if w 0 = some (bar l) then 0 else f (Word.push l w) := by
  rw [branch, pull_apply, Word.smul_letter, cut_apply]
  simp only [first_push, ite_not]

theorem branch_cut (t l : κ × Bool) (f : C(Word κ, ℤ)) [DecidableEq κ] :
    branch t (cut l f) = if t = l then branch t f else 0 := by
  ext w
  rw [branch_apply, cut_apply]
  by_cases h : w 0 = some (bar t)
  · by_cases ht : t = l <;> simp [branch_apply, ht, h]
  · rw [(first_push t w).mpr h]
    by_cases he : t = l <;> simp [he, branch_apply, h]

theorem branch_add (l : κ × Bool) (f g : C(Word κ, ℤ)) :
    branch l (f + g) = branch l f + branch l g := by
  ext w
  simp only [branch_apply, add_apply]
  split <;> simp

theorem depth_branch (l : κ × Bool) {f : C(Word κ, ℤ)} {n : ℕ}
    (h : Depth (n + 2) f) : Depth (n + 1) (branch l f) := by
  intro x y e
  rw [branch_apply, branch_apply, e 0 (by omega)]
  split
  · rfl
  next hn =>
    have hx : x 0 ≠ some (bar l) := by rwa [e 0 (by omega)]
    rw [Word.push_of_ne hx, Word.push_of_ne hn]
    apply h
    rintro (_ | i) hi
    · rfl
    · exact e i (by omega)

variable [Fintype κ]

/-- The partition at depth `n + 1`, evaluated recursively. -/
def level : ℕ → C(Word κ, ℤ) → ℤ
  | 0, f => (1 - (Fintype.card κ : ℤ)) * f Word.empty +
      ∑ i : κ, f (Word.push (i, true) Word.empty)
  | n + 1, f => (1 - (Fintype.card κ : ℤ)) * f Word.empty +
      ∑ l : κ × Bool, level n (branch l f)

theorem level_add (n : ℕ) (f g : C(Word κ, ℤ)) :
    level n (f + g) = level n f + level n g := by
  induction n generalizing f g with
  | zero =>
    simp only [level, add_apply, Finset.sum_add_distrib, mul_add]
    abel
  | succ n ih =>
    simp only [level, add_apply, branch_add, ih, Finset.sum_add_distrib, mul_add]
    abel

@[simp] theorem level_zero (n : ℕ) : level n (0 : C(Word κ, ℤ)) = 0 := by
  have h := level_add n (0 : C(Word κ, ℤ)) 0
  rw [add_zero] at h
  omega

omit [Fintype κ] in
theorem branch_empty (l : κ × Bool) (f : C(Word κ, ℤ)) :
    branch l f Word.empty = f (Word.push l Word.empty) := by
  rw [branch_apply, ite_eq_right (by simp [Word.empty])]

/-- On a cylinder of depth one, a positive last letter contributes one and a
negative last letter contributes zero. -/
theorem first_level (l : κ × Bool) {f : C(Word κ, ℤ)} (h : Depth 1 f) :
    level 0 (branch l f) = if l.2 then f (Word.push l Word.empty) else 0 := by
  classical
  let v := f (Word.push l Word.empty)
  have h₁ : ∀ i : κ, branch l f (Word.push (i, true) Word.empty) =
      v - (if (i, true) = bar l then v else 0) := by
    intro i
    have he : (Word.empty : Word κ) 0 ≠ some (bar (i, true)) := by simp [Word.empty]
    rw [branch_apply, Word.push_of_ne he, Word.cons_zero]
    by_cases hi : (i, true) = bar l
    · simp [hi]
    rw [ite_eq_right (by simpa), ite_eq_right hi, sub_zero]
    apply h
    intro j hj
    obtain rfl : j = 0 := by omega
    have hne : Word.cons (i, true) Word.empty he 0 ≠ some (bar l) := by simpa
    rw [(first_push _ _).mpr hne, (first_push _ _).mpr (by simp [Word.empty])]
  rw [level, branch_empty, Finset.sum_congr rfl (fun i _ => h₁ i), Finset.sum_sub_distrib]
  obtain ⟨k, b⟩ := l
  cases b <;> simp [bar, v] <;> ring

theorem stable {n : ℕ} {f : C(Word κ, ℤ)} (h : Depth (n + 1) f) :
    level (n + 1) f = level n f := by
  induction n generalizing f with
  | zero =>
    rw [level, level, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [first_level _ h]
  | succ n ih =>
    simp only [level]
    congr 1
    exact Finset.sum_congr rfl fun l _ => ih (depth_branch l h)

omit [Fintype κ] in
theorem depth_mono {f : C(Word κ, ℤ)} {n m : ℕ} (h : Depth n f) (h' : n ≤ m) :
    Depth m f := fun x y e => h x y fun i hi => e i (hi.trans_le h')

theorem stable_from {f : C(Word κ, ℤ)} {n m : ℕ} (h : Depth (n + 1) f) (hn : n ≤ m) :
    level m f = level n f := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => exact (stable (depth_mono h (Nat.succ_le_succ hnm))).trans ih

/-- The integral is the common value at all sufficiently large depths. -/
def integral (f : C(Word κ, ℤ)) : ℤ := level (has_depth f).choose f

theorem integral_eq {f : C(Word κ, ℤ)} {n : ℕ} (h : Depth (n + 1) f) :
    integral f = level n f := by
  let m := (has_depth f).choose
  exact (stable_from (has_depth f).choose_spec (le_max_left m n)).symm.trans
    (stable_from h (le_max_right m n))

theorem integral_add (f g : C(Word κ, ℤ)) :
    integral (f + g) = integral f + integral g := by
  obtain ⟨n, hf⟩ := has_depth f
  obtain ⟨m, hg⟩ := has_depth g
  have h₁ := depth_mono hf (Nat.succ_le_succ (le_max_left n m))
  have h₂ := depth_mono hg (Nat.succ_le_succ (le_max_right n m))
  have h : Depth (max n m + 1) (f + g) := fun x y e =>
    congrArg₂ (· + ·) (h₁ x y e) (h₂ x y e)
  rw [integral_eq h, integral_eq h₁, integral_eq h₂, level_add]

theorem integral_one : integral (1 : C(Word κ, ℤ)) = 1 := by
  rw [integral_eq (n := 0) (fun _ _ _ => rfl)]
  simp [level]

theorem level_cut (n : ℕ) (l : κ × Bool) (f : C(Word κ, ℤ)) :
    level (n + 1) (cut l f) = level n (branch l f) := by
  classical
  rw [level, cut_apply, ite_eq_right (by simp [Word.empty]), mul_zero, zero_add]
  rw [Finset.sum_eq_single l]
  · simp [branch_cut]
  · intro t _ ht
    simp [branch_cut, ht]
  · simp

theorem integral_cut (l : κ × Bool) (f : C(Word κ, ℤ)) :
    integral (cut l f) = integral (branch l f) := by
  obtain ⟨n, hf⟩ := has_depth (cut l f)
  obtain ⟨m, hg⟩ := has_depth (branch l f)
  rw [integral_eq (n := max n m + 1) (depth_mono hf (by omega)),
    integral_eq (n := max n m) (depth_mono hg (by omega)), level_cut]

/-- Split both sides at the letter that cancels. Each part on one side
is exactly the allowed-tail calculation for a part on the other. -/
theorem integral_letter (l : κ × Bool) (f : C(Word κ, ℤ)) :
    integral (pull (FreeGroup.mk [l]) f) = integral f := by
  let g := pull (FreeGroup.mk [l]) f
  have hg : cut (bar l) g + branch l f = g := by
    ext w
    rw [add_apply, cut_apply, branch_apply]
    unfold g
    rw [pull_apply, Word.smul_letter]
    split <;> simp
  have hf : branch (bar l) g + cut l f = f := by
    ext w
    rw [add_apply, branch_apply, cut_apply, bar_bar]
    unfold g
    rw [pull_apply, Word.smul_letter, Word.push_push_bar]
    split <;> simp
  exact calc
    integral g = integral (cut (bar l) g + branch l f) := congrArg integral hg.symm
    _ = integral (branch (bar l) g + cut l f) := by
      rw [integral_add, integral_add, integral_cut, integral_cut l f]
    _ = integral f := congrArg integral hf

theorem integral_inv (g : FreeGroup κ) (f : C(Word κ, ℤ)) :
    integral (pull g f) = integral f := by
  induction g using FreeGroup.induction_on generalizing f with
  | one => rw [show pull (1 : FreeGroup κ) f = f by ext; simp]
  | of i => exact integral_letter (i, true) f
  | inv_of i _ => exact integral_letter (i, false) f
  | mul g h hg hh =>
    rw [show pull (g * h) f = pull h (pull g f) by ext; simp [mul_smul], hh, hg]

end Boundary

open Boundary

/-- **Lemma 1(a).** An invariant integral charge on all finite and infinite words. -/
def lemma1a (κ : Type*) [Fintype κ] : Charge (FreeGroup κ) (Word κ) ℤ where
  val := {
    toFun := integral
    map_zero' := by simp [integral]
    map_add' := integral_add }
  unit := integral_one
  inv := integral_inv

namespace Boundary

variable {κ : Type*} [Fintype κ] [Nonempty κ]

section FiniteChange

open Classical

omit [Fintype κ] [Nonempty κ] in
private theorem stops {w : Word κ} (h : ¬w.IsInfinite) : ∃ n, w n = none := by
  by_contra! he
  exact h he

omit [Nonempty κ] in
/-- Two continuous integer-valued extensions that agree on the ends differ
on a compact set of isolated words. The singleton cover has a finite subcover. -/
theorem finite_disagreement {f g : C(Word κ, ℤ)} (he : ∀ x : ends κ, f x = g x) :
    {w | f w ≠ g w}.Finite := by
  let A := {w | f w ≠ g w}
  have hc : IsClosed A := (isClosed_discrete {p : ℤ × ℤ | p.1 ≠ p.2}).preimage
    (f.continuous.prodMk g.continuous)
  have ho (w : A) : IsOpen ({w.val} : Set (Word κ)) := by
    obtain ⟨n,hn⟩ := stops (w := w.val) (fun hw => w.property (he ⟨w.val,hw⟩))
    exact isOpen_singleton hn
  obtain ⟨S,hS⟩ := hc.isCompact.elim_finite_subcover (fun w : A => {w.val}) ho
    (fun w hw => Set.mem_iUnion.mpr ⟨⟨w,hw⟩,rfl⟩)
  apply (S.finite_toSet.image Subtype.val).subset
  intro w hw
  obtain ⟨u,hu,e⟩ := Set.mem_iUnion₂.mp (hS hw)
  exact ⟨u,hu,Eq.symm e⟩

/-- The characteristic function of one finite word. -/
def atom (w : Word κ) (hw : ¬w.IsInfinite) : C(Word κ, ℤ) :=
  ⟨_,(show IsClopen ({w} : Set (Word κ)) from
    ⟨isClosed_singleton,isOpen_singleton (stops hw).choose_spec⟩).continuous_indicator (continuous_const (y := (1 : ℤ)))⟩

omit [Fintype κ] [Nonempty κ] in
theorem atom_apply (w : Word κ) (hw : ¬w.IsInfinite) (v : Word κ) :
    atom w hw v = if v = w then 1 else 0 := by
  change ({w} : Set (Word κ)).indicator (fun _ => (1 : ℤ)) v = _
  simp [Set.indicator]

omit [Fintype κ] [Nonempty κ] in
private theorem eq_empty_iff (w : Word κ) : w = Word.empty ↔ w 0 = none := by
  refine ⟨fun e => e ▸ rfl,fun h => Word.ext fun i => ?_⟩
  change w i = none
  induction i with
  | zero => exact h
  | succ i ih => exact w.ended ih

omit [Nonempty κ] in
/-- Every finite word has the weight of the empty word, namely `1-r`. -/
theorem integral_atom (w : Word κ) (hw : ¬w.IsInfinite) :
    integral (atom w hw) = 1 - (Fintype.card κ : ℤ) := by
  obtain ⟨n,hn⟩ := stops hw
  obtain ⟨g,rfl⟩ := Word.exists_smul_empty hn
  have val (v : Word κ) : pull g (atom _ hw) v = if v 0 = none then 1 else 0 := by
    rw [pull_apply,atom_apply,(MulAction.injective g).eq_iff]
    by_cases h : v 0 = none <;> simp [eq_empty_iff,h]
  have d : Depth (0 + 1) (pull g (atom _ hw)) := by
    intro x y h
    rw [val,val,h 0 (by decide)]
  rw [← integral_inv g,integral_eq d,level,val,ite_eq_left (by rfl),mul_one]
  have e (i : κ) : pull g (atom _ hw) (Word.push (i,true) Word.empty) = 0 := by
    rw [val,(first_push _ _).mpr (by simp [Word.empty]),ite_eq_right (by simp)]
  simp [e]

omit [Nonempty κ] in
/-- The difference of the integral charges is the sum over the finite
disagreement set, each changed value weighted by the singleton mass. -/
theorem integral_finite_change {f g : C(Word κ, ℤ)} (he : ∀ x : ends κ, f x = g x) :
    integral f - integral g =
      (∑ w ∈ (finite_disagreement he).toFinset, (f w - g w)) * (1 - (Fintype.card κ : ℤ)) := by
  let D := (finite_disagreement he).toFinset
  have mem (w : Word κ) : w ∈ D ↔ f w ≠ g w := Set.Finite.mem_toFinset _
  have finite (w : Word κ) (h : w ∈ D) : ¬w.IsInfinite :=
    fun hw => (mem w).mp h (he ⟨w,hw⟩)
  let a (w : Word κ) : C(Word κ, ℤ) := if h : w ∈ D then atom w (finite w h) else 0
  have eq : f - g = ∑ w ∈ D, (f w - g w) • a w := by
    ext v
    rw [sub_apply,sum_apply]
    have away (w : Word κ) (hw : w ∈ D) (e : w ≠ v) : ((f w - g w) • a w) v = 0 := by
      rw [smul_apply]
      simp [a,hw,atom_apply,Ne.symm e]
    by_cases hv : v ∈ D
    · rw [Finset.sum_eq_single_of_mem v hv away,smul_apply]
      simp [a,hv,atom_apply]
    rw [Finset.sum_eq_zero (fun w hw => away w hw (fun e => hv (e ▸ hw)))]
    exact sub_eq_zero.mpr (not_not.mp (mt (mem v).mpr hv))
  change (lemma1a κ).val f - (lemma1a κ).val g = _
  rw [← map_sub,eq,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [map_zsmul,zsmul_eq_mul]
  change (f w - g w) * integral (a w) = _
  simp [a,show w ∈ D from hw,integral_atom]

/-- §3.2, Lemma 1(b). Finite alterations do not change the residue. -/
theorem integral_congr {f g : C(Word κ, ℤ)}
    (he : ∀ x : ends κ, f x = g x) :
    (integral f : ZMod (Fintype.card κ - 1)) = integral g := by
  have hz : (1 - (Fintype.card κ : ℤ) : ℤ) = -((Fintype.card κ - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    ring
  rw [← sub_eq_zero,← Int.cast_sub,integral_finite_change he,hz,Int.cast_mul,Int.cast_neg,
    Int.cast_natCast,ZMod.natCast_self,neg_zero,mul_zero]

/-- The corresponding congruence at any common depth of computation. -/
theorem level_congr {f g : C(Word κ, ℤ)} {n : ℕ}
    (hf : Depth (n + 1) f) (hg : Depth (n + 1) g)
    (he : ∀ w : Word κ, w.IsInfinite → f w = g w) :
    (level n f : ZMod (Fintype.card κ - 1)) = level n g := by
  rw [← integral_eq hf,← integral_eq hg]
  exact integral_congr fun x => he _ x.property

end FiniteChange

def residue (f : C(ends κ, ℤ)) : ZMod (Fintype.card κ - 1) :=
  integral (exists_extension f).choose

theorem residue_eq (f : C(ends κ, ℤ)) (g : C(Word κ, ℤ)) (h : ∀ x : ends κ, g x = f x) :
    residue f = integral g :=
  integral_congr fun x => ((exists_extension f).choose_spec x).trans (h x).symm

theorem residue_add (f g : C(ends κ, ℤ)) :
    residue (f + g) = residue f + residue g := by
  obtain ⟨F, hf⟩ := exists_extension f
  obtain ⟨G, hg⟩ := exists_extension g
  rw [residue_eq _ (F + G) (fun x => congrArg₂ (· + ·) (hf x) (hg x)),
    residue_eq f F hf, residue_eq g G hg, integral_add, Int.cast_add]

theorem residue_inv (g : FreeGroup κ) (f : C(ends κ, ℤ)) : residue (pull g f) = residue f := by
  obtain ⟨F, hf⟩ := exists_extension f
  rw [residue_eq (pull g f) (pull g F) (fun x => hf (g • x)), residue_eq f F hf, integral_inv]

end Boundary

/-- **Lemma 1(b).** The residue of the integral charge on the free boundary. -/
def lemma1b (κ : Type*) [Fintype κ] [Nonempty κ] :
    Charge (FreeGroup κ) (ends κ) (ZMod (Fintype.card κ - 1)) where
  val := {
    toFun := residue
    map_zero' := by
      rw [residue_eq _ 0 (fun _ => rfl)]
      simp [integral]
    map_add' := residue_add }
  unit := by
    change residue (1 : C(ends κ, ℤ)) = 1
    rw [residue_eq _ 1 (fun _ => rfl), Boundary.integral_one, Int.cast_one]
  inv := residue_inv

namespace Boundary

variable {κ : Type*}

/-- The first-letter cylinder in the space of ends. -/
def cylinder (l : κ × Bool) : Set (ends κ) := {x | x.val 0 = some l}

theorem clopen_cylinder (l : κ × Bool) : IsClopen (cylinder l) :=
  (Word.isClopen_letter 0 (some l)).preimage continuous_subtypeVal

theorem nonempty_cylinder (l : κ × Bool) : (cylinder l).Nonempty := by
  let w : Word κ := ⟨fun _ => some l, fun _ => ⟨(fun h => by cases h), fun t e he => by
    obtain rfl := Option.some.inj e
    exact bar_ne l (Option.some.inj he).symm⟩⟩
  exact ⟨⟨w, fun _ => by simp [w]⟩, rfl⟩

instance nonemptyEnds [Nonempty κ] : Nonempty (ends κ) := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  exact ⟨⟨_, (constantWord_mem i).1⟩⟩

/-- **(6).** Each pair fills its own copy and all the `2r` cylinders partition the boundary. -/
theorem equation6 (κ : Type*) :
    IsSolution Set.univ Prod.fst (fun i : κ × Bool => cond i.2 1 (FreeGroup.of i.1))
      (cylinder (κ := κ)) := by
  refine ⟨isPacking_of_pairs (g := FreeGroup.of) ?_ ?_, ?_⟩
  · exact fun _ _ _ h h' => Option.some.inj (h.symm.trans h')
  · intro i y
    change y.val 0 = some (i, true) ↔
      ((FreeGroup.mk [(i, false)] • y : ends κ) : Word κ) 0 ≠ some (i, false)
    rw [SubMulAction.val_smul, Word.smul_letter, Ne, first_push, not_not]
    rfl
  · intro x _
    exact Option.ne_none_iff_exists'.mp (x.property 0)

end Boundary

end

end Paper5
