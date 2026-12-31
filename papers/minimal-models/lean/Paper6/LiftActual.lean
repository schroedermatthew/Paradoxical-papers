import Paper6.LiftActualInput
import Paper6.Background

/-! # Residuals of the actual partial assignments (§§7.1, 10.2)

One copy is indexed by c. The arrays have a root coordinate for each
lifted positive generator and each arrow label at each finite layer.
A coordinate at v is read at the translated point v⁻¹ • x. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5 Paper5.Reduction Paper5.Exterior Paper6.Flow Paper6.Ray

variable {Γ X C : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {K : C → ℕ} [∀ c, NeZero (K c)] {m n ℓ h q : ℕ}
  {d : Basis Γ m} {A : Graph Γ X n ℓ}

/-- §10.2. Partial assignments on all copies, with no residual bounds
or chosen edges among the inputs. -/
structure Partial (A : Graph Γ X n ℓ) (d : Basis Γ m) (K : C → ℕ) [∀ c, NeZero (K c)]
    (q : ℕ) where
  P : C → Set X
  cl : ∀ c, IsClopen (P c)
  p : C → ℤ
  copy : ∀ c, p c = q ∨ p c = (q:ℤ)+1
  f : ∀ c, Fin (K c) → Index m → C(X,ℤ)
  a : ∀ c, Fin (K c) → Fin n → C(X,ℤ)
  boundF : ∀ c i j x, |f c i j x| ≤ 1
  boundA : ∀ c i t x, |a c i t x| ≤ 1
  loops : ∀ c i t x, A.step t x = 1 → a c i t x = 0
  zeroF : ∀ c i j x, x ∉ P c → (d.pos j)⁻¹ • x ∉ P c → f c i j x = 0
  zeroA : ∀ c i t x, x ∉ P c → A.step t x • x ∉ P c → a c i t x = 0
  inside : ∀ c i x, x ∈ P c → layerDiv A d.pos (f c) (a c) i x = p c

namespace Partial
variable (u : Partial A d K q)

def I (c : C) : C(X,ℤ) := charFn ⟨(u.P c)ᶜ,(u.cl c).compl⟩

theorem active (c : C) (x : X) : u.I c x = 1 ↔ x ∉ u.P c := by
  rw [I,charFn_apply]
  split
  · rename_i h
    exact iff_of_true rfl h
  · rename_i h
    exact iff_of_false (by decide) h

variable {S : Finset Γ} {D : Proper S} {hs : d.S ⊆ S} {ha : ∀ s ∈ A.T, s⁻¹ ∈ S}

/-- Equation (14) for the base sites of each copy. -/
def Counts (D : Proper S) (hs : d.S ⊆ S) (ha : ∀ s ∈ A.T, s⁻¹ ∈ S) (h : ℕ) : Prop :=
  ∀ c x, Incident ((fixedCounts d D hs).combine (A.arrowCounts x D ha))
    (sitesOf (Γ := Γ) (u.P c) x) h

variable (count : u.Counts D hs ha h)

include count in
theorem ineligible (x : X) (c : C) (hx : u.I c x = 1) :
    (univ \ eligible d u.I x c).card ≤ h := by
  have eq : univ \ eligible d u.I x c =
      univ.filter (fun j => (d.pos j)⁻¹ • x ∈ u.P c) := by
    ext j
    simp [eligible,u.active]
  rw [eq]
  have e := incident_at_root d D hs A ha x (u.P c) ((u.active _ _).mp hx) (count c x)
  omega

/-- Forget continuity and look at one copy of the §7.1 input. -/
def pre (c : C) : PreRow A d (K c) q where
  P := u.P c
  p := u.p c
  copy := u.copy c
  f i j x := u.f c i j x
  a i t x := u.a c i t x
  boundF := u.boundF c
  boundA := u.boundA c
  loops := u.loops c
  zeroF := u.zeroF c
  zeroA := u.zeroA c
  inside := u.inside c

include count in
theorem exterior (c : C) (i : Fin (K c)) (x : X) (hx : x ∉ u.P c) :
    |layerDiv A d.pos (u.f c) (u.a c) i x| ≤ (h:ℤ) :=
  (u.pre c).exterior (count c) i x hx

variable [ContinuousConstSMul Γ X]

/-- Write the partial divergence as a continuous root function. -/
def divergence (c : C) (i : Fin (K c)) : C(X,ℤ) :=
  (∑ j, (u.f c i j - pull (d.pos j) (u.f c (prev (K c) i) j))) + A.arrowSum (u.a c i)

theorem divergence_apply (c : C) (i : Fin (K c)) (x : X) :
    u.divergence c i x = layerDiv A d.pos (u.f c) (u.a c) i x := by
  simp only [divergence,add_apply,sum_apply,sub_apply,pull_apply,A.arrowSum_apply,layerDiv]

def missing (l : Layers K) : C(X,ℤ) :=
  ContinuousMap.const X (u.p l.1) - u.divergence l.1 ((ZMod.finEquiv _).symm l.2)

theorem missing_apply (c : C) (i : Fin (K c)) (x : X) :
    u.missing ⟨c,ZMod.finEquiv _ i⟩ x = u.p c - layerDiv A d.pos (u.f c) (u.a c) i x := by
  simp [missing,u.divergence_apply]

include count in
theorem missing_bound (l : Layers K) (x : X) (hx : u.I l.1 x = 1) :
    u.p l.1 - h ≤ u.missing l x ∧ u.missing l x ≤ u.p l.1 + h := by
  obtain ⟨c,j⟩ := l
  obtain ⟨i,rfl⟩ := (ZMod.finEquiv (K c)).surjective j
  rw [u.missing_apply]
  have b := u.exterior count c i x ((u.active c x).mp hx)
  rw [abs_le] at b
  dsimp only
  omega

/-- §10.2. Construct the forest input directly from prescribed arrays.
The value of h is for all incidences together. -/
def residual (count : u.Counts D hs ha h) (size : q = 2*h+4) (room : q+2*h+4 ≤ m+3) :
    Residual X d K h q where
  I := u.I
  r := u.missing
  p := u.p
  copy := u.copy
  size := size
  room := room
  holes := u.ineligible count
  off := by
    rintro x ⟨c,j⟩ hx
    obtain ⟨i,rfl⟩ := (ZMod.finEquiv (K c)).surjective j
    have h : x ∈ u.P c := by_contra fun he => hx ((u.active c x).mpr he)
    rw [u.missing_apply,u.inside c i x h,sub_self]
  lower x l hx := (u.missing_bound count l x hx).1
  upper x l hx := (u.missing_bound count l x hx).2

theorem background (count : u.Counts D hs ha h) (size : q = 2*h+4)
    (room : q+2*h+4 ≤ m+3) (c : C) :
    (∑ i, (u.residual count size room).r ⟨c,i⟩) -
      ((K c : ℤ) * u.p c) • 1 ∈ differences Γ X :=
  (u.residual count size room).background A c (u.f c) (u.a c) (u.missing_apply c)

end Partial
end Paper6.Lift
