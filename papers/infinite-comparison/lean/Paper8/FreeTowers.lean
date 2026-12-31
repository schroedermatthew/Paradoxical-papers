import Mathlib.GroupTheory.FreeGroup.Orbit
import Paper8.TowerDefs

/-! A concrete two-tower quotient for Theorem C. Given E of reduced
length at most n, prepend a^(n+1) b^(2n+2) to the two positive cones.
Every e in E leaves the final a intact. Its position can be read from
the product because the following block of b's is longer than the
entire preceding word. -/

open FreeGroup
namespace Paper8

namespace FreeTowers

abbrev F := FreeGroup (Fin 2)
abbrev Letter := Fin 2 × Bool
private abbrev a : F := of 0
private abbrev b : F := of 1

private lemma ends (n : ℕ) (e : F) (he : e.toWord.length < n) :
    (e * a^n).toWord.getLast? = some (0, true) := by
  induction n generalizing e with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', ← mul_assoc]
    by_cases h : e.toWord.getLast? = some (0, false)
    · obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp h
      rw [hl, List.length_append, List.length_singleton] at he
      apply ih
      rw [a, of, toWord_mul_mk_eq, Bool.not_true, ite_eq_left h, hl]
      simp
      omega
    · have last : (e * a).toWord.getLast? = some (0,true) := by
        rw [a, of, toWord_mul_mk_eq, Bool.not_true, ite_eq_right h, List.concat_eq_append]
        simp
      clear ih he h
      induction n with
      | zero => simpa
      | succ n ih =>
        rw [pow_succ, ← mul_assoc]
        generalize e * a * a ^ n = g at *
        rw [a, of, toWord_mul_mk_eq, Bool.not_true, ih]
        simp

private lemma positive (x : F) (i : Fin 2) (hx : x ∈ startsWith (i,true))
    (m : ℕ) : (b^m * x).toWord = List.replicate m (1,true) ++ x.toWord := by
  change x.toWord[0]? = some (i,true) at hx
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    change (mk [(1,true)] * (b^m * x)).toWord = _
    rw [toWord_mk_mul_eq]
    rw [ih, List.replicate_succ]
    cases m with
    | zero => simp [List.head?_eq_getElem?, hx]
    | succ m => simp [List.replicate_succ]

private lemma formed (g x : F) (i : Fin 2) (hx : x ∈ startsWith (i,true))
    (last : g.toWord.getLast? = some (0,true)) (m : ℕ) :
    (g * (b^m * x)).toWord = g.toWord ++ (List.replicate m (1,true) ++ x.toWord) := by
  have h : (a * (b^m * x)).toWord = (0,true) :: (b^m * x).toWord := by
    rw [a, of, toWord_mk_mul_eq, positive x i hx]
    change x.toWord[0]? = some (i,true) at hx
    cases m with
    | zero => simp [List.head?_eq_getElem?, hx]
    | succ m => simp [List.replicate_succ]
  rw [toWord_mul, ← positive x i hx]
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp last
  have r₁ := isReduced_toWord (x := g)
  have r₂ := isReduced_toWord (x := a * (b^m * x))
  rw [hl] at r₁ ⊢
  rw [h] at r₂
  exact (r₁.append_overlap r₂ (by simp)).reduce_eq

private lemma position {l k u v : List Letter} {m : ℕ} (hk : k.length < m)
    (eq : (l ++ [(0,true)]) ++ (List.replicate m (1,true) ++ u) =
          (k ++ [(0,true)]) ++ (List.replicate m (1,true) ++ v)) :
    k.length ≤ l.length := by
  by_contra! h
  simp only [List.append_assoc, List.singleton_append] at eq
  have e := congrArg (fun s => s[k.length]?) eq
  rw [List.getElem?_append_right h.le, List.getElem?_append_right le_rfl, Nat.sub_self,
    show k.length - l.length = (k.length - l.length - 1) + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega),
    List.getElem?_replicate, ite_eq_left (by omega)] at e
  simp at e


private lemma distinguish {n : ℕ} {x y e f : F} {i j : Fin 2}
    (he : e.toWord.length < n) (hf : f.toWord.length < n)
    (hx : x ∈ startsWith (i,true)) (hy : y ∈ startsWith (j,true))
    (eq : e * (a^n * b^(2*n) * x) = f * (a^n * b^(2*n) * y)) :
    e = f ∧ i = j := by
  have hw := congrArg toWord eq
  rw [mul_assoc (a^n), mul_assoc (a^n), ← mul_assoc e, ← mul_assoc f,
    formed _ x i hx (ends n e he), formed _ y j hy (ends n f hf)] at hw
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp (ends n e he)
  obtain ⟨k, hk⟩ := List.getLast?_eq_some_iff.mp (ends n f hf)
  have bound (g : F) (h : g.toWord.length < n) (s : List Letter)
      (hs : (g * a^n).toWord = s ++ [(0,true)]) : s.length < 2*n := by
    have hu := norm_mul_le g (a^n)
    rw [norm_of_pow] at hu
    simp only [FreeGroup.norm, hs, List.length_append, List.length_singleton] at hu
    omega
  rw [hl, hk] at hw
  have heq := le_antisymm (position (bound _ he l hl) hw.symm) (position (bound _ hf k hk) hw)
  have h : e = f := by
    apply mul_right_cancel (b := a^n)
    apply toWord_inj.mp
    rw [hl, hk]
    exact List.append_inj_left hw (by simp [heq])
  subst f
  have hxy : x = y := mul_left_cancel (mul_left_cancel eq)
  subst y
  have hi : some (i,true) = some (j,true) := Eq.trans (Eq.symm hx) hy
  exact ⟨rfl, congrArg Prod.fst (Option.some.inj hi)⟩

/-- The two positive cones cover after translating each cone back by
its initial generator. A word cannot begin with both inverse letters. -/
private lemma cover (z : F) : ∃ i : Fin 2, of i * z ∈ startsWith (i,true) := by
  by_cases h : z ∈ startsWith ((0 : Fin 2),false)
  · have hh : z ∉ startsWith ((1 : Fin 2),false) :=
      (startsWith.disjoint_iff_ne.mpr (by decide :
        ((0 : Fin 2),false) ≠ (1,false))).notMem_of_mem_left h
    exact ⟨1,startsWith_mk_mul z hh⟩
  · exact ⟨0,startsWith_mk_mul z h⟩

end FreeTowers

open FreeTowers

theorem free_towers : Towers (FreeGroup (Fin 2)) 2 := by
  intro E
  let n := E.sup (fun g => g.toWord.length) + 1
  have hn (g) (hg : g ∈ E) : g.toWord.length < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun g => g.toWord.length) hg)
  let t := a^n * b^(2*n)
  refine ⟨fun i => (fun x => t*x) '' startsWith (i,true),
    fun i => (of i)⁻¹ * t⁻¹, ?_, ?_⟩
  · rintro e he f hf i j _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    exact distinguish (hn e he) (hn f hf) hx hy eq
  · intro z
    obtain ⟨i,hi⟩ := cover z
    exact ⟨i,_,⟨_,hi,rfl⟩, by simp [mul_assoc]⟩

end Paper8
