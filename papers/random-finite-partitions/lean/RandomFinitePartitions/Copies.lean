import RandomFinitePartitions.Palette

/-! # §2.2. Copy all rows, including infinite rows, before rounding -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

theorem replicated {A : Type} {v : A → ℝ} {t : ℝ} (p : ∀ a, 0 ≤ v a) (s : HasSum v t)
    (L k : ℕ) :
    HasSum (fun z : A × Fin k => v z.1 / L) (k * (t / L)) := by
  let w (z : A × Fin k) := v z.1 / L
  have eq (a : A) : (∑' i : Fin k, w (a,i)) = k * (v a / L) := by
    rw [tsum_fintype]
    simp [w]
  have outer : HasSum (fun a => ∑' i : Fin k, w (a,i)) (k * (t / L)) := by
    simp_rw [eq]
    exact (s.div_const _).mul_left _
  have m : Summable w := (summable_prod_of_nonneg (fun z => div_nonneg (p _) (Nat.cast_nonneg _))).mpr
    ⟨fun _ => (hasSum_fintype _).summable,outer.summable⟩
  have e := m.tsum_prod.trans outer.tsum_eq
  rw [← e]
  exact m.hasSum

variable (B : Geometry E)

def length {x z : X} (e : E.r x z) : ℕ := Nat.find (B.large x z e).exists

theorem meet {x z : X} (e : E.r x z) : z ∈ B.W (length B e) x :=
  Nat.find_spec (B.large x z e).exists

theorem le_iff {x z : X} (e : E.r x z) (n) : length B e ≤ n ↔ z ∈ B.W n x :=
  ⟨fun l => B.mono l (meet B e),fun m => Nat.find_min' _ m⟩

def strip (L h : ℕ) (x z : X) :=
  z ∈ B.W h x ∧ (h < L ∨ z ∉ B.W (h-L) x)

theorem interval {x z : X} (e : E.r x z) (L h) : strip B L h x z ↔
    length B e ≤ h ∧ h < length B e + L := by
  rw [strip,← le_iff B e,← le_iff B e]
  omega

variable {B} {r : ℕ}

namespace Palette
variable (U : Palette B r)

abbrev Neighbor (E : Setoid X) (x : X) := {z : X // E.r x z}

def key (x : X) (a k : ℕ) (s : Neighbor E x × Fin k) : C :=
  let h := length B s.1.prop + a + s.2.val
  (h,U.paint h s.1.val)

theorem key_fits (x : X) (a k : ℕ) (s : Neighbor E x × Fin k) :
    U.fits (U.key x a k s) x s.1.val :=
  ⟨(le_iff B s.1.prop _).mp (by simp [key]; omega),rfl⟩

theorem key_inj (x : X) (a k : ℕ) : Function.Injective (U.key x a k) := by
  intro s t h
  have e := U.key_fits x a k s
  rw [h] at e
  have z : s.1 = t.1 := Subtype.ext (U.agree (B.self _ _) e (U.key_fits x a k t))
  refine Prod.ext z (Fin.ext ?_)
  have l : length B s.1.prop + a + s.2.val = length B t.1.prop + a + t.2.val :=
    congrArg Prod.fst h
  rw [z] at l
  omega

variable [StandardBorelSpace X]

def enabled (L : ℕ) (x : X) (c : C) :=
  U.fits c x (U.center c x) ∧ strip B L c.1 x (U.center c x)

def row (p : Kernel E) (L : ℕ) (x : X) (c : C) :=
  if U.enabled L x c then p.p x (U.center c x) / L else 0

theorem nonneg (p : Kernel E) (L : ℕ) (x : X) (c : C) : 0 ≤ U.row p L x c :=
  ite_nonneg (div_nonneg (p.pos _ _) (Nat.cast_nonneg _)) le_rfl

theorem value (p : Kernel E) {x z : X} {c : C} {L : ℕ}
    (m : U.fits c x z) (h : strip B L c.1 x z) :
    U.row p L x c = p.p x z / L := by
  have eq := U.decoded m
  have e : U.enabled L x c := by rw [enabled,eq]; exact ⟨m,h⟩
  rw [row,ite_eq_left e,eq]

theorem total (p : Kernel E) (L : ℕ) (pos : 0 < L) (x : X) : HasSum (U.row p L x) 1 := by
  have o (c : C) (n : c ∉ range (U.key x 0 L)) : U.row p L x c = 0 := by
    apply ite_eq_right
    intro e
    let z := U.center c x
    have hz : E.r x z := B.sub _ _ _ e.1.1
    obtain ⟨l,u⟩ := (interval B hz L c.1).mp e.2
    have i : c.1 - length B hz < L := by omega
    apply n
    refine ⟨(⟨z,hz⟩,⟨_,i⟩),?_⟩
    change (length B hz + 0 + (c.1 - length B hz),U.paint _ z) = c
    rw [show length B hz + 0 + (c.1 - length B hz) = c.1 by omega]
    exact Prod.ext rfl e.1.2
  have e : (U.row p L x ∘ U.key x 0 L) =
      fun s : Neighbor E x × Fin L => p.p x s.1.val / L := by
    funext s
    apply U.value p (U.key_fits x 0 L s)
    rw [interval B s.1.prop]
    simp [key]
  rw [← (U.key_inj x 0 L).hasSum_iff o,e]
  have h : HasSum (fun z : Neighbor E x => p.p x z.val) 1 :=
    (hasSum_subtype_iff_of_support_subset (s := {z | E.r x z})
      (fun z a => by_contra fun n => a (p.sub _ _ n))).mpr (p.total x)
  have d := replicated (fun z : Neighbor E x => p.pos x z.val) h L L
  rwa [mul_div_cancel₀ _ (by exact_mod_cast pos.ne' : (L:ℝ) ≠ 0)] at d

theorem measurable {A : Type} [MeasurableSpace A] (p : A → Kernel E)
    (m : Measurable fun s : A × X × X => (p s.1).p s.2.1 s.2.2) (L : ℕ) (c : C) :
    Measurable fun s : A × X => U.row (p s.1) L s.2 c := by
  have z : Measurable fun s : A × X => U.center c s.2 :=
    (U.center_measurable c).comp measurable_snd
  have h (i) := (B.borel i).comp (measurable_snd.prodMk z)
  have active : Measurable fun s : A × X => U.enabled L s.2 c :=
    ((h _).and (((U.test _).comp z).eq measurable_const)).and
      ((h _).and (measurable_const.or (h _).not))
  exact Measurable.ite active.setOf
    ((m.comp (measurable_fst.prodMk (measurable_snd.prodMk z))).div_const _) measurable_const

end Palette
end RandomFinitePartitions.Coupling
