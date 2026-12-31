import Paper6.BoardLocus

/-! # Reading a partial assignment over a parameter space (§7.1)

Use the same rule on a discrete orbit at a finite stage and on the
entire marked factor at the limit. -/

noncomputable section
namespace Paper6.Board
open Classical Function Set Topology TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes
open EdgeValues

variable {Γ B Z : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F} {J : ℕ → Shape Γ} {w : ℕ → P.space}
  {S : Finset Γ} {D : Proper S} {E : ℕ → Set B} {X : SubMulAction Γ P.space}
  {H : MarkSetup D P.readings} {t : ℕ → Test Γ B}
  [TopologicalSpace Z] [MulAction Γ Z]

structure Input (H : MarkSetup D P.readings) (J : ℕ → Shape Γ) (E : ℕ → Set B)
    (w : ℕ → P.space) (t : ℕ → Test Γ B) (Z : Type) [TopologicalSpace Z] [MulAction Γ Z] where
  base : C(Z,B)
  eqv : ∀ (g : Γ) z, base (g • z) = g • base z
  mark : Z → ℕ → Set Γ
  cl : ∀ i v, IsClopen {z | v ∈ mark z i}
  shift : ∀ (g : Γ) z i v, v ∈ mark (g • z) i ↔ g⁻¹*v ∈ mark z i
  valid : ∀ z, Valid H J E w t (base z) (mark z)

namespace Input
variable (u : Input H J E w t Z)

def region (k : ℕ) : Set Z := {z | 1 ∈ ⋃ n, protectedAt J (u.mark z) k n}
def pre (k : ℕ) (z : Z) := EdgeValues.initial J w (u.mark z) k
def Solves (k : ℕ) (z : Z) (a : Track Γ (Ltr F k)) :=
  Fills P J (u.base z) (u.mark z) k (u.pre k z) a

def Solutions [MeasurableSpace Z] (k : ℕ) : Prop :=
  (∃ a : Z → Track Γ (Ltr F k), (∀ z, u.Solves k z (a z)) ∧
    (∀ v, Measurable fun z => a z v) ∧ ∀ (g : Γ) z, a (g • z) = g • a z) ∧
  ∀ z ∉ u.region k, ∃ a b, u.Solves k z a ∧ u.Solves k z b ∧ a ≠ b

theorem open_region (k) : IsOpen (u.region k) := protected_open u.cl J _ _

theorem sites (k : ℕ) (z : Z) (v : Γ) :
    v⁻¹ • z ∈ u.region k ↔ v ∈ ⋃ n, protectedAt J (u.mark z) k n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    have q := shift_protected (J := J) u.shift v (v⁻¹ • z) k n v (by simpa)
    exact mem_iUnion.mpr ⟨n,by simpa using q⟩
  intro h
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨n,shift_protected u.shift v⁻¹ z k n 1 (by simpa)⟩

theorem pre_shift (k : ℕ) (g : Γ) (z : Z) (v : Γ) (s : F.slot k) :
    u.pre k (g • z) (g*v) s = u.pre k z v s := by
  suffices eq : values J w (u.mark (g • z)) k (g*v) s = values J w (u.mark z) k v s by
    simp only [pre,EdgeValues.initial,eq]
  ext a
  constructor
  · rintro ⟨i,x,⟨hi,hx,ha⟩,e⟩
    exact ⟨i,g⁻¹*x,⟨hi,(u.shift _ _ _ _).mp hx,by simpa [mul_assoc] using ha⟩,
      by simpa [mul_assoc] using e⟩
  rintro ⟨i,x,⟨hi,hx,ha⟩,e⟩
  exact ⟨i,g*x,⟨hi,(u.shift _ _ _ _).mpr (by simpa),by simpa [mul_assoc] using ha⟩,
    by simpa [mul_assoc] using e⟩

theorem at_root (k : ℕ) (z : Z) (v : Γ) (s : F.slot k) :
    u.pre k (v⁻¹ • z) 1 s = u.pre k z v s := by
  simpa using u.pre_shift k v⁻¹ z v s

theorem pre_meas [MeasurableSpace Z] [BorelSpace Z] (tr : Transport H) (k v s) :
    Measurable (fun z => u.pre k z v s) :=
  EdgeValues.measurable tr u.valid u.cl k v s

theorem count (move : Moves H) (k : ℕ) (z : Z) :
    Incident (H.G (u.base z)) {v : Γ | v⁻¹ • z ∈ u.region k} H.h := by
  have e : {v : Γ | v⁻¹ • z ∈ u.region k} = ⋃ n, protectedAt J (u.mark z) k n :=
    Set.ext fun v => u.sites k z v
  rw [e]
  exact ((u.valid z).incident move k).2

end Input

end Paper6.Board
