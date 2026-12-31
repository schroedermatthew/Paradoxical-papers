import Mathlib.Topology.ClopenBox
import Paper6.MarkBase

/-!
# Scheduled cylinders, §6.1

One discrete reading is either a mark, a label digit or a flow slot.
Label digits and flow slots may be interleaved in each row. Unused slots
read zero. A finite base test is a single clopen set.
-/

noncomputable section
namespace Paper6
open Classical Finset Topology TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes

abbrev Probe (Γ : Type) := Γ × ℕ × Option ℕ

/-- None records a mark. Some r records the r-th reading in the row. -/
structure Readings (Γ B W : Type) where
  base : W → B
  mark : W → ℕ → Set Γ
  row : W → ℕ → Γ → ℕ → ℤ

variable {Γ B W : Type} [TopologicalSpace B]

abbrev Test (Γ B : Type) [TopologicalSpace B] := Clopens B × Finset (Probe Γ × ℤ)

namespace Readings
variable (R : Readings Γ B W)

def observe (w : W) (p : Probe Γ) : ℤ :=
  match p.2.2 with
  | none => if p.1 ∈ R.mark w p.2.1 then 1 else 0
  | some r => R.row w p.2.1 p.1 r

def record (w : W) : B × (Probe Γ → ℤ) := (R.base w,R.observe w)

def cylinder (T : Test Γ B) : Set W :=
  {w | R.base w ∈ T.1 ∧ ∀ p ∈ T.2, R.observe w p.1 = p.2}

variable [TopologicalSpace W]

theorem clopen (h : IsInducing R.record) (T : Test Γ B) : IsClopen (R.cylinder T) := by
  have eq : R.cylinder T =
      R.base ⁻¹' (T.1 : Set B) ∩ ⋂ p ∈ T.2, {w | R.observe w p.1 = p.2} := by
    ext w
    simp [cylinder]
  rw [eq]
  refine (T.1.isClopen.preimage h.continuous.fst).inter
    (isClopen_biInter_finset fun p _ => ?_)
  exact (isClopen_discrete ({p.2} : Set ℤ)).preimage
    ((continuous_apply p.1).comp h.continuous.snd)

/-- The scheduled tests form a basis on any subspace carrying these
coordinates with the induced topology. -/
theorem basis [ZeroDimensionalSpace B] (h : IsInducing R.record)
    {U : Set W} (hu : IsOpen U) {x : W} (hx : x ∈ U) :
    ∃ T, x ∈ R.cylinder T ∧ R.cylinder T ⊆ U := by
  obtain ⟨V,hv,rfl⟩ := h.isOpen_iff.mp hu
  obtain ⟨O,P,ho,xo,hp,xp,sub⟩ := mem_nhds_prod_iff'.mp
    (hv.mem_nhds (show (R.base x,R.observe x) ∈ V from hx))
  obtain ⟨C,hc,xc,inc⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open xo ho
  obtain ⟨F,u,uf,fp⟩ := isOpen_pi_iff.mp hp _ xp
  let T : Test Γ B := (⟨C,hc⟩, F.image fun p => (p,R.observe x p))
  refine ⟨T,⟨xc,?_⟩,?_⟩
  · intro p e
    obtain ⟨q,_,rfl⟩ := mem_image.mp e
    rfl
  · rintro y ⟨yc,eq⟩
    refine sub ⟨inc yc,fp ?_⟩
    intro p e
    have he : R.observe y p = R.observe x p := eq _ (mem_image_of_mem _ e)
    change R.observe y p ∈ u p
    rw [he]
    exact (uf p e).2

end Readings

namespace Test

def Ready (T : Test Γ B) (n : ℕ) : Prop :=
  ∀ p ∈ T.2, match p.1.2.2 with
    | none => p.1.2.1 < n
    | some _ => p.1.2.1 ≤ n

def support (T : Test Γ B) : Finset Γ := T.2.image fun p => p.1.1

def whole : Test Γ B := (⊤,∅)

def chosen (R : Readings Γ B W) (T : Test Γ B) (n : ℕ) (A : Set W) : Test Γ B :=
  if T.Ready n ∧ (R.cylinder T ∩ A).Nonempty then T else whole

theorem choose_witness (R : Readings Γ B W) (T : Test Γ B) (n : ℕ) {A : Set W}
    (ha : A.Nonempty) :
    (chosen R T n A).Ready n ∧ (R.cylinder (chosen R T n A) ∩ A).Nonempty := by
  unfold chosen
  split
  · assumption
  obtain ⟨w,hw⟩ := ha
  exact ⟨by simp [Ready,whole],w,⟨Set.mem_univ _,by simp [whole]⟩,hw⟩

def Repeats (t : ℕ → Test Γ B) : Prop :=
  ∀ T m, ∃ n ≥ m, t n = T

/-- §6.1. Schedule every cylinder arbitrarily far out in the sequence. -/
theorem schedule [Countable Γ] [SecondCountableTopology B] [CompactSpace B] [T2Space B]
    [TotallyDisconnectedSpace B] : ∃ t : ℕ → Test Γ B, Repeats t := by
  have : Countable (Clopens B) := Clopens.countable_iff_secondCountable.mpr inferInstance
  obtain ⟨s,hs⟩ := exists_surjective_nat (Test Γ B)
  refine ⟨fun n => s n.unpair.1,fun T m => ?_⟩
  obtain ⟨a,rfl⟩ := hs T
  exact ⟨Nat.pair a m,Nat.right_le_pair _ _,by simp only [Nat.unpair_pair]⟩

theorem Repeats.late {t : ℕ → Test Γ B} (h : Repeats t) (T : Test Γ B) (m : ℕ) :
    ∃ n ≥ m, t n = T ∧ T.Ready n := by
  let f := fun p : Probe Γ × ℤ => p.1.2.1 + 1
  obtain ⟨n,hn,eq⟩ := h T (max m (T.2.sup f))
  refine ⟨n,(le_max_left _ _).trans hn,eq,fun p hp => ?_⟩
  have h' : p.1.2.1 + 1 ≤ n := (le_sup (f := f) hp).trans ((le_max_right _ _).trans hn)
  split <;> omega

/-- Include the required ball, all tested sources and both endpoints
of each tested flow slot. -/
theorem seed [Group Γ] {S : Finset Γ} (D : Proper S) (T : Test Γ B) (n : ℕ)
    (target : Probe Γ → Γ) :
    ∃ N : Finset Γ, (∀ v, D.d 1 v ≤ n+1 → v ∈ N) ∧ T.support ⊆ N ∧
      ∀ p ∈ T.2, target p.1 ∈ N := by
  refine ⟨(D.finite 1 (n+1)).toFinset ∪ (T.support ∪ T.2.image (fun p => target p.1)),
    fun _ e => mem_union_left _ ((Set.Finite.mem_toFinset _).mpr e),
    subset_union_left.trans subset_union_right,?_⟩
  exact fun p hp => mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hp))

end Test

end Paper6
