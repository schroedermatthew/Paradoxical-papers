import LampSpeed.BinaryClasses
import LampSpeed.BinaryBlocks

/-! Section 5. The maximum in A depends only on the new class. Hence A
translates by the source height on this class, and B does so one stage later. -/

open Set Filter
open scoped Classical
noncomputable section
namespace LampSpeed.Binary.Exhaustion

variable {G X : Type} [Group G] [MeasurableSpace X] [MulAction G X]
  [Countable G] [StandardBorelSpace X] (E : Exhaustion G X) (χ : G → ℤ)

/-- Height from the least point of the new class. -/
def relHt (n : ℕ) (x : X) : ℤ := χ (enum G (E.idx (n+1) x))⁻¹

lemma meas_relHt [MeasurableConstSMul G X] (n : ℕ) : Measurable (E.relHt χ n) :=
  (measurable_of_countable fun i => χ (enum G i)⁻¹).comp (E.meas_idx _)

lemma translate (add : ∀ g t, χ (g*t) = χ g + χ t) {g : G} {n : ℕ} {x : X}
    (h : (E.H (n+1)).r x (g • x)) : E.relHt χ n (g • x) = E.relHt χ n x + χ g := by
  let a := enum G (E.idx (n+1) x)
  let b := enum G (E.idx (n+1) (g • x))
  have hab : a • x = b • (g • x) := E.rep_eq h
  have ha : a = b*g := inv_mul_eq_one.mp (E.free x (a⁻¹ * (b*g)) (by
    rw [mul_smul, mul_smul, ← hab, inv_smul_smul]))
  change χ b⁻¹ = χ a⁻¹ + χ g
  have he : b⁻¹ = g * a⁻¹ := by rw [ha,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]
  rw [he,add,add_comm]

omit [Countable G] [StandardBorelSpace X] in
section
/-- The fallback value for a group element outside the class is the one at x. -/
def sample (n : ℕ) (f : X → ℤ) (x : X) (g : G) : ℤ :=
  if (E.H n).r x (g • x) then f (g • x) else f x

lemma samples (n : ℕ) (f : X → ℤ) (x : X) :
    range (E.sample n f x) = f '' {y | (E.H n).r x y} := by
  ext t
  constructor
  · rintro ⟨g,rfl⟩
    unfold sample
    split
    · next h => exact ⟨_,h,rfl⟩
    · exact ⟨_,E.refl n x,rfl⟩
  · rintro ⟨y,h,rfl⟩
    obtain ⟨g,rfl⟩ := E.related h
    exact ⟨g,by simp [sample,show (E.H n).r x (g • x) from h]⟩

def peak (n : ℕ) (f : X → ℤ) (x : X) := ⨆ g, E.sample n f x g

lemma le_peak (n : ℕ) (f : X → ℤ) (x : X) : f x ≤ E.peak n f x := by
  have hb : BddAbove (range (E.sample n f x)) := by
    rw [E.samples]
    exact ((E.finite n x).image f).bddAbove
  calc
    f x = E.sample n f x (1:G) := by simp [sample]
    _ ≤ E.peak n f x := le_ciSup hb _

lemma same_peak {n : ℕ} {x y : X} (h : (E.H n).r x y) (f : X → ℤ) :
    E.peak n f x = E.peak n f y := by
  have hs : {z | (E.H n).r x z} = {z | (E.H n).r y z} := Set.ext (E.same h)
  unfold peak iSup
  rw [E.samples,E.samples,hs]

end

omit [StandardBorelSpace X] in
lemma meas_peak [MeasurableConstSMul G X] (n : ℕ) {f : X → ℤ} (hf : Measurable f) :
    Measurable (E.peak n f) :=
  Measurable.iSup fun g =>
    Measurable.ite (E.meas_rel n measurable_id (measurable_const_smul g)).setOf
      (hf.comp (measurable_const_smul g)) hf

def anchor (n : ℕ) (b : X → ℤ) (x : X) : ℤ :=
  E.relHt χ n x + 1 + E.peak (n+1) (b - E.relHt χ n) x

def B : ℕ → X → ℤ :=
  Nat.rec (motive := fun _ => X → ℤ) (fun _ => 0)
    (fun n prev x => E.anchor χ n prev x + E.position n x)

def A (n : ℕ) : X → ℤ := E.anchor χ n (E.B χ n)

lemma B_eq (n : ℕ) (x : X) :
    E.B χ (n+1) x = E.A χ n x + E.position n x := rfl

lemma meas_anchor [MeasurableConstSMul G X] (n : ℕ) {b : X → ℤ} (hb : Measurable b) :
    Measurable (E.anchor χ n b) :=
  ((E.meas_relHt χ n).add_const _).add (E.meas_peak _ (hb.sub (E.meas_relHt χ n)))

lemma meas_B [MeasurableConstSMul G X] (n : ℕ) : Measurable (E.B χ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (E.meas_anchor χ n ih).add (E.meas_position n)

lemma meas_A [MeasurableConstSMul G X] (n : ℕ) : Measurable (E.A χ n) :=
  E.meas_anchor χ n (E.meas_B χ n)

def blocks : Blocks X where
  A := E.A χ
  B := E.B χ
  origin _ := rfl
  start n x := by
    have h := E.le_peak (n+1) (E.B χ n - E.relHt χ n) x
    rw [Pi.sub_apply] at h
    unfold A anchor
    omega
  finish n x := by
    rw [E.B_eq]
    have := E.positive n x
    omega

lemma meas_bit [MeasurableConstSMul G X] (i : ℤ) :
    Measurable (fun x => (E.blocks χ).bit x i) :=
  (E.blocks χ).measurable_bit (E.meas_A χ) (E.meas_B χ) i

lemma tail (add : ∀ g t, χ (g*t) = χ g + χ t) (g : G) (x : X) :
    ∀ᶠ n in atTop, E.A χ n (g • x) = E.A χ n x + χ g ∧
      E.B χ (n+1) (g • x) = E.B χ (n+1) x + χ g := by
  obtain ⟨N,hN⟩ := (E.orbit x (g • x)).mpr ⟨g,rfl⟩
  refine eventually_atTop.2 ⟨N,fun n hn => ?_⟩
  have h : (E.H n).r x (g • x) := by
    induction n,hn using Nat.le_induction with
    | base => exact hN
    | succ n _ ih => exact E.step n _ _ ih
  have he : E.A χ n (g • x) = E.A χ n x + χ g := by
    have hs := E.step n _ _ h
    unfold A anchor
    rw [E.translate χ add hs,← E.same_peak hs]
    omega
  exact ⟨he,by rw [E.B_eq,E.B_eq,he,← E.equal_position h]; omega⟩

lemma orbit_injective {x y : X} (h : ∃ g : G, g • x = y)
    (eq : ∀ i, (E.blocks χ).bit x i = (E.blocks χ).bit y i) : x = y := by
  obtain ⟨n,hn⟩ := (E.orbit x y).mpr h
  induction n with
  | zero => exact E.initial _ _ hn
  | succ n ih =>
    apply ih
    apply E.separate hn
    have a : E.A χ n x = E.A χ n y := ((E.blocks χ).recover eq n).2
    have b : E.B χ (n+1) x = E.B χ (n+1) y := ((E.blocks χ).recover eq (n+1)).1
    rw [E.B_eq,E.B_eq,a] at b
    omega

end LampSpeed.Binary.Exhaustion
