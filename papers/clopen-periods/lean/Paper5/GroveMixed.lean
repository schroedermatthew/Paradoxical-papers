import Paper5.GrovePolynomial

/-!
# Mixed finite differences of binary tests

The full difference of a squarefree monomial is one. A test missing
even one of the specified variables gives zero.
-/
noncomputable section
namespace Paper5.Grove
open Classical Finset
variable {I : Type}

abbrev Cube (I : Type) := (I → Bool) → ℤ

def setBit (i : I) (b : Bool) : Cube I →+ Cube I where
  toFun f u := f (Function.update u i b)
  map_add' _ _ := rfl
  map_zero' := rfl

def mixed : List I → Cube I →+ Cube I
  | [] => AddMonoidHom.id _
  | i :: t => (mixed t).comp (setBit i true - setBit i false)

theorem mixed_ignore (t : List I) (i : I) (hi : i ∈ t)
    (f : Cube I) (h : ∀ b c : I → Bool, (∀ j, j ≠ i → b j = c j) → f b = f c) :
    mixed t f = 0 := by
  induction t generalizing f with
  | nil => simp at hi
  | cons a t ih =>
    rw [mixed,AddMonoidHom.comp_apply]
    by_cases e : a = i
    · subst a
      have eq : (setBit i true - setBit i false) f = 0 := by
        funext u
        apply sub_eq_zero.mpr
        apply h
        intro j hj
        simp [hj]
      rw [eq,map_zero]
    apply ih ((List.mem_cons.mp hi).resolve_left (Ne.symm e))
    intro b c he
    change f (Function.update b a true) - f (Function.update b a false) =
      f (Function.update c a true) - f (Function.update c a false)
    apply congrArg₂ (fun x y : ℤ => x - y)
    · apply h
      intro j hj
      by_cases t : j = a
      · simp [t]
      simp [t,he j hj]
    · apply h
      intro j hj
      by_cases t : j = a
      · simp [t]
      simp [t,he j hj]

def cubeTest (T : Finset I) (r : ℤ) : Cube I :=
  fun u => r * ∏ i ∈ T, ((u i).toNat : ℤ)

theorem mixed_prod (t : List I) (ht : t.Nodup) (r : ℤ) (u : I → Bool) :
    mixed t (cubeTest t.toFinset r) u = r := by
  induction t with
  | nil => simp [mixed,cubeTest]
  | cons a t ih =>
    obtain ⟨ha,h⟩ := List.nodup_cons.mp ht
    rw [mixed,AddMonoidHom.comp_apply,List.toFinset_cons]
    have eq : (setBit a true - setBit a false) (cubeTest (insert a t.toFinset) r) =
        cubeTest t.toFinset r := by
      funext b
      change cubeTest _ _ (Function.update b a true) - cubeTest _ _ (Function.update b a false) = _
      simp only [cubeTest,prod_insert (show a ∉ t.toFinset by simpa using ha),Function.update_self,
        Bool.toNat_true,Bool.toNat_false,Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,mul_zero,sub_zero]
      congr 1
      apply prod_congr rfl
      intro j hj
      have he : j ≠ a := by rintro rfl; exact ha (List.mem_toFinset.mp hj)
      simp [he]
    rw [eq,ih h]

end Paper5.Grove
