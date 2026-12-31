import Paper2.BoxEmbedding
import Paper2.FiniteSplit
import Paper2.ThreeSheets

/-!
# The cone for Proposition 2 (§3.3)

Use the alternative proof via a splitting value. A counter records the
count up to the threshold. A second coordinate remembers the residue
even after the counter has reached the threshold. We embed their joint
image by the root and square construction from Paper 2.
-/

noncomputable section
namespace Paper5.Model
open Paper2
variable {t d : ℕ}

def countMap (t d : ℕ) : ℕ →+ BoxCone t 1 × ZMod d where
  toFun n := (BoxCone.clip t (fun _ => n), n)
  map_zero' := by apply Prod.ext; exact rfl; exact Nat.cast_zero
  map_add' m n := by
    apply Prod.ext
    · exact BoxCone.clip_add t (fun _ => m) (fun _ => n)
    · exact Nat.cast_add m n

def Pattern {Q : Type*} [AddCommMonoid Q] (a : Q) (t d : ℕ) : Prop :=
  ∀ i j : ℕ, i ≠ j → (i • a = j • a ↔ t ≤ i ∧ t ≤ j ∧ (d : ℤ) ∣ (j : ℤ) - i)

theorem Pattern.map {Q M : Type*} [AddCommMonoid Q] [AddCommMonoid M]
    {a : Q} (f : Q →+ M) (hf : Function.Injective f) :
    Pattern (f a) t d ↔ Pattern a t d := by
  simp only [Pattern, ← map_nsmul, hf.eq_iff]

theorem counts : Pattern (countMap t d 1) t d := by
  intro i j ne
  rw [← map_nsmul, ← map_nsmul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  change (BoxCone.clip t (fun _ : Fin 1 => i), (i : ZMod d)) =
    (BoxCone.clip t (fun _ => j), (j : ZMod d)) ↔ _
  have modEq : (d : ℤ) ∣ (j : ℤ) - i ↔ (i : ZMod d) = j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      sub_eq_zero, eq_comm]
  rw [modEq, Prod.mk.injEq]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨le_of_not_gt (fun lt => ne ?_), le_of_not_gt (fun lt => ne.symm ?_), e⟩
    · exact congrFun (BoxCone.clip_inj_of_lt (fun _ => lt) h) 0
    · exact congrFun (BoxCone.clip_inj_of_lt (fun _ => lt) h.symm) 0
  · rintro ⟨hi,hj,e⟩
    refine ⟨?_,e⟩
    rw [BoxCone.clip_eq_peak (i := (0 : Fin 1)) hi,
      BoxCone.clip_eq_peak (i := (0 : Fin 1)) hj]

def counter (t d : ℕ) : AddSubmonoid (BoxCone t 1 × ZMod d) :=
  AddSubmonoid.map (countMap t d) ⊤

theorem conical [NeZero t] (a b : (counter t d)) (e : a + b = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨x,_,hx⟩ := a.property
  obtain ⟨y,_,hy⟩ := b.property
  have hz : countMap t d (x+y) = 0 := by
    rw [map_add,hx,hy]
    exact congrArg Subtype.val e
  have eq : (fun _ : Fin 1 => x+y) = 0 :=
    BoxCone.clip_eq_zero.mp (congrArg Prod.fst hz)
  have hv : x+y = 0 := congrFun eq 0
  obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hv
  exact ⟨Subtype.ext (hx.symm.trans (map_zero _)), Subtype.ext (hy.symm.trans (map_zero _))⟩

/-- Proposition 2, §3.3. The countable union of the cones in the root
and square construction already realizes the counter and all finite
refinements. Its generators retain their original equalities. -/
theorem realize_pattern (ht : 0 < t) (hd : 0 < d) :
    ∃ (Q : Type) (_ : AddCommMonoid Q) (_ : Countable Q), Refines Q ∧ DivisibleCone Q ∧
      (∀ x y : Q, x+y = 0 → x = 0 ∧ y = 0) ∧ ∃ v : Q, Pattern v t d := by
  have : NeZero t := ⟨ht.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  let T := counter t d
  let u : T := ⟨countMap t d 1, 1, trivial, rfl⟩
  have hu : Pattern u t d := (Pattern.map T.subtype T.subtype_injective).mp counts
  let C : Ambient.Cone := { M := T, conical := conical }
  obtain ⟨M,mon,hct,hc,hs,hr,f,hf⟩ := Ambient.countable_ambient Ambient.canStep C
  have v : Pattern (f u) t d := (Pattern.map f hf).mpr hu
  refine ⟨M,mon,hct,refines_of_square hc hs,?_,hc,f u,v⟩
  intro x n hn
  obtain ⟨y,hy,_⟩ := hr x n hn 0 0 rfl
  exact ⟨y,hy⟩

theorem Pattern.scale {Q : Type*} [AddCommMonoid Q] {a : Q}
    (hp : Pattern a (3*t) (3*d)) : Pattern ((3 : ℕ) • a) t d := by
  intro i j ne
  rw [← mul_smul, ← mul_smul, mul_comm i, mul_comm j, hp _ _ (by omega)]
  push_cast
  rw [← mul_sub, mul_dvd_mul_iff_left (by norm_num : (3:ℤ) ≠ 0)]
  simp only [Nat.mul_le_mul_left_iff (by decide : 0 < 3)]

end Paper5.Model
