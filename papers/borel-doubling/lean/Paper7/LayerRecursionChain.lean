import Paper7.LayerRecursionStep

/-! # Paper 7, §14.4. The sequence of compatible stages

The generator belonging to the next letter is in all subsequent
prefix subgroups. It commutes with every subsequent generator since
the latter is in the corresponding descendant copy.
-/

noncomputable section
open Function Set
namespace Paper7.Layer
variable {G I : Type} [Group G] [Countable G] {n : ℕ}

structure Chain (j : I → Cyclic n × G →* G) (selected : List I → free G → I)
    (good : List I → free G → Prop) where
  stage : ℕ → Stage j good
  letter : ℕ → I
  root : (stage 0).word = []
  next : ∀ k, (stage k).Next selected (stage (k+1)) (letter k)

variable {j : I → Cyclic n × G →* G} {selected : List I → free G → I}
    {good : List I → free G → Prop}

theorem chain [MeasurableSpace I] [NeZero n] (marks : Partition j)
    (h : Choice j selected good) : Nonempty (Chain j selected good) := by
  choose next letter ok using fun A : Stage j good => A.advance marks h
  let stage := fun k => next^[k] (Stage.first j h.bottom)
  have step (k) : stage (k+1) = next (stage k) := iterate_succ_apply' _ _ _
  exact ⟨⟨stage,fun k => letter (stage k),rfl,fun k => by rw [step];exact ok _⟩⟩

namespace Chain
variable (A : Chain j selected good)

abbrev word (k) := (A.stage k).word
abbrev sets (k) := (A.stage k).labels
def Y := ⋂ k, A.sets k

theorem extend (k) : A.word (k+1) = A.word k ++ [A.letter k] := (A.next k).1

theorem length (k) : (A.word k).length = k := by
  induction k with
  | zero => rw [word,A.root]; rfl
  | succ k ih => simp [A.extend,ih]

theorem nested (k) : A.sets (k+1) ⊆ A.sets k := (A.next k).2.1

theorem chosen (k) (x) (hx : x ∈ A.Y) : selected (A.word k) x = A.letter k :=
  (A.next k).2.2 x (mem_iInter.mp hx _)

theorem valid (stable : ClassInvariant j good) (k) (x) (hx : x ∈ A.Y) :
    good (A.word k) x := (A.stage k).covered stable x (mem_iInter.mp hx k)

abbrev push (k) := arm j (A.word k) (A.letter k)

theorem increasing : Monotone fun k => H j (A.word k) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [A.extend]
  exact H_le _ _ _

theorem later {k l : ℕ} (lt : k < l) (b : Cyclic n) :
    A.push k b ∈ H j (A.word l) := by
  have mem : A.push k b ∈ H j (A.word (k+1)) := by
    rw [A.extend]
    exact arm_mem _ _ _ _
  exact A.increasing lt mem

theorem pair (k l : ℕ) (a b : Cyclic n) : Commute (A.push k a) (A.push l b) := by
  rcases lt_trichotomy k l with lt|rfl|gt
  · exact H_central j (A.later lt a) _
  · exact (Commute.all a b).map (A.push k)
  · exact (H_central j (A.later gt b) _).symm

/-- The multiplicative generator corresponds to the additive residue one. -/
def generator (n : ℕ) : Cyclic n := Multiplicative.ofAdd (1 : ZMod n)

theorem generator_order (n : ℕ) : generator n ^ n = 1 := by
  rw [generator,← ofAdd_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rfl

theorem generator_pow [NeZero n] (b : Cyclic n) : generator n ^ b.toAdd.val = b := by
  rw [generator,← ofAdd_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  rfl

def motion (k : ℕ) : free G ≃ₜ free G := Homeomorph.smul (A.push k (generator n))

theorem motion_iterate (k m : ℕ) :
    (A.motion k : free G → free G)^[m] =
      fun x => A.push k (generator n ^ m) • x := by
  simp only [map_pow]
  exact smul_iterate (α := free G) (A.push k (generator n)) m

theorem motion_order (k : ℕ) : (A.motion k : free G → free G)^[n] = id := by
  rw [A.motion_iterate,generator_order,map_one]
  exact funext fun x => one_smul _ x

theorem motion_comm (k l : ℕ) : Function.Commute (A.motion k) (A.motion l) := by
  intro x
  change A.push k (generator n) • A.push l (generator n) • x =
    A.push l (generator n) • A.push k (generator n) • x
  rw [← mul_smul,← mul_smul,(A.pair k l _ _).eq]

theorem motion_later (k l : ℕ) (lt : k < l) : A.motion k '' A.sets l ⊆ A.sets l :=
  image_subset_iff.mpr ((A.stage l).maps _ (A.later lt _))

end Chain
end Paper7.Layer
