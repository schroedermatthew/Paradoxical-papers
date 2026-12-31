import Paper3.AssemblyFamilies

/-!
# Paper 3, §7.1: Color classes, palette permutations, matching indices, and `AssembledV`
-/

noncomputable section
open Classical Filter Topology
open Paper3.TreeSpec Paper3.BlockTreeSpec Paper3.PartialForests Paper3.TreeMarkov
open Paper3.Charges Paper3.MinimalCenter Paper3.BaireCompletion Paper3.TableAlgebra

namespace Paper3
namespace Assembly

/-! ### 3. Concrete §7.1 vertex space, embeddings, terminal decomposition, and charge `μV` -/

/-- Color classes `c ≠ cThree d hd` (§6.3, §7.2). -/
abbrev ColClass (d : ℕ) (hd : 3 ≤ d) := {c : Fin (d + 1) // c ≠ cThree d hd}

/-- §7.2 palette permutation `π_c = Equiv.swap 1 c`: sends local `1` (1-indexed `2`) to `c` and
fixes `cThree = 2` (1-indexed `3`) whenever `c ≠ cThree`. -/
def palettePerm {d : ℕ} (hd : 3 ≤ d) (c : Fin (d + 1)) : Equiv.Perm (Fin (d + 1)) :=
  Equiv.swap ⟨1, by omega⟩ c

theorem palettePerm_one {d : ℕ} (hd : 3 ≤ d) (c : Fin (d + 1)) :
    palettePerm hd c ⟨1, by omega⟩ = c := by
  simp [palettePerm]

theorem palettePerm_cThree {d : ℕ} (hd : 3 ≤ d) {c : Fin (d + 1)} (hc : c ≠ cThree d hd) :
    palettePerm hd c (cThree d hd) = cThree d hd := by
  unfold palettePerm
  exact Equiv.swap_apply_of_ne_of_ne (by simp [cThree, Fin.ext_iff]) hc.symm

/-- Index type for the base forest `M₀` before adding Lemma B.1 matchings. -/
inductive BaseIdx (d : ℕ) where
  | oldT0 (c : Fin (d + 1))
  | oldT1 (c : Fin (d + 1))
  | oldU0 (c : Fin (d + 1))
  | oldU1 (c : Fin (d + 1))
  | term0
  | term1
  | qId
  | qRot
deriving DecidableEq

instance (d : ℕ) : Fintype (BaseIdx d) :=
  Fintype.ofEquiv ((Fin 4 × Fin (d + 1)) ⊕ Fin 4)
    { toFun := fun x => match x with
        | Sum.inl (0, c) => BaseIdx.oldT0 c
        | Sum.inl (1, c) => BaseIdx.oldT1 c
        | Sum.inl (2, c) => BaseIdx.oldU0 c
        | Sum.inl (3, c) => BaseIdx.oldU1 c
        | Sum.inr 0 => BaseIdx.term0
        | Sum.inr 1 => BaseIdx.term1
        | Sum.inr 2 => BaseIdx.qId
        | Sum.inr 3 => BaseIdx.qRot
      invFun := fun i => match i with
        | BaseIdx.oldT0 c => Sum.inl (0, c)
        | BaseIdx.oldT1 c => Sum.inl (1, c)
        | BaseIdx.oldU0 c => Sum.inl (2, c)
        | BaseIdx.oldU1 c => Sum.inl (3, c)
        | BaseIdx.term0 => Sum.inr 0
        | BaseIdx.term1 => Sum.inr 1
        | BaseIdx.qId => Sum.inr 2
        | BaseIdx.qRot => Sum.inr 3
      left_inv := fun x => by
        rcases x with ⟨k, c⟩ | k
        · fin_cases k <;> rfl
        · fin_cases k <;> rfl
      right_inv := fun i => by cases i <;> rfl }

/-- Index type for the §7.1 new matchings added by Lemma B.1. -/
inductive NewIdx (d : ℕ) (hd : 3 ≤ d) (g : Fin d → ℕ) where
  | rj0 (k : Fin (d - 2)) (c : ColClass d hd) (z : GBox g)
  | rj1 (k : Fin (d - 2)) (c : ColClass d hd) (z : GBox g)
  | qExtra (k : Fin (d - 3))
  | beta
  | gamma
  | alpha (c : ColClass d hd) (z : GBox g)

def newIdxToSum {d : ℕ} {hd : 3 ≤ d} {g : Fin d → ℕ} :
    NewIdx d hd g →
      (((Fin (d - 2) × ColClass d hd × GBox g) ⊕ (Fin (d - 2) × ColClass d hd × GBox g)) ⊕
        ((Fin (d - 3) ⊕ Bool) ⊕ (ColClass d hd × GBox g)))
  | .rj0 k c z => Sum.inl (Sum.inl (k, c, z))
  | .rj1 k c z => Sum.inl (Sum.inr (k, c, z))
  | .qExtra k => Sum.inr (Sum.inl (Sum.inl k))
  | .beta => Sum.inr (Sum.inl (Sum.inr false))
  | .gamma => Sum.inr (Sum.inl (Sum.inr true))
  | .alpha c z => Sum.inr (Sum.inr (c, z))

instance (d : ℕ) (hd : 3 ≤ d) (g : Fin d → ℕ) : Fintype (NewIdx d hd g) :=
  Fintype.ofEquiv
    (((Fin (d - 2) × ColClass d hd × GBox g) ⊕ (Fin (d - 2) × ColClass d hd × GBox g)) ⊕
      ((Fin (d - 3) ⊕ Bool) ⊕ (ColClass d hd × GBox g)))
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl (k, c, z)) => NewIdx.rj0 k c z
        | Sum.inl (Sum.inr (k, c, z)) => NewIdx.rj1 k c z
        | Sum.inr (Sum.inl (Sum.inl k)) => NewIdx.qExtra k
        | Sum.inr (Sum.inl (Sum.inr false)) => NewIdx.beta
        | Sum.inr (Sum.inl (Sum.inr true)) => NewIdx.gamma
        | Sum.inr (Sum.inr (c, z)) => NewIdx.alpha c z
      invFun := newIdxToSum
      left_inv := fun x => by
        rcases x with (⟨k, c, z⟩ | ⟨k, c, z⟩) | ((k | b) | ⟨c, z⟩)
        · rfl
        · rfl
        · rfl
        · cases b <;> rfl
        · rfl
      right_inv := fun i => by cases i <;> rfl }

/-- Index type for the §7.2 colored pieces gluing all base + new matchings into `d + 1` colors. -/
inductive PieceIdx (d : ℕ) (hd : 3 ≤ d) (g : Fin d → ℕ) where
  | oldT0 (c : Fin (d + 1))
  | oldT1 (c : Fin (d + 1))
  | oldU0 (c : Fin (d + 1))
  | oldU1 (c : Fin (d + 1))
  | term0 (c : ColClass d hd)
  | term1 (c : ColClass d hd)
  | qId
  | qRot
  | rj0 (k : Fin (d - 2)) (c : ColClass d hd) (z : GBox g)
  | rj1 (k : Fin (d - 2)) (c : ColClass d hd) (z : GBox g)
  | qExtra (k : Fin (d - 3))
  | beta
  | gamma
  | alphaJ0 (c : ColClass d hd) (z : GBox g)
  | alphaR0 (c : ColClass d hd)

def pieceIdxToSum {d : ℕ} {hd : 3 ≤ d} {g : Fin d → ℕ} :
    PieceIdx d hd g →
      (((Fin 4 × Fin (d + 1)) ⊕ (Bool × ColClass d hd) ⊕ Bool) ⊕
        (((Fin (d - 2) × ColClass d hd × GBox g) ⊕ (Fin (d - 2) × ColClass d hd × GBox g)) ⊕
          ((Fin (d - 3) ⊕ Bool) ⊕ ((ColClass d hd × GBox g) ⊕ ColClass d hd))))
  | .oldT0 c => Sum.inl (Sum.inl (0, c))
  | .oldT1 c => Sum.inl (Sum.inl (1, c))
  | .oldU0 c => Sum.inl (Sum.inl (2, c))
  | .oldU1 c => Sum.inl (Sum.inl (3, c))
  | .term0 c => Sum.inl (Sum.inr (Sum.inl (false, c)))
  | .term1 c => Sum.inl (Sum.inr (Sum.inl (true, c)))
  | .qId => Sum.inl (Sum.inr (Sum.inr false))
  | .qRot => Sum.inl (Sum.inr (Sum.inr true))
  | .rj0 k c z => Sum.inr (Sum.inl (Sum.inl (k, c, z)))
  | .rj1 k c z => Sum.inr (Sum.inl (Sum.inr (k, c, z)))
  | .qExtra k => Sum.inr (Sum.inr (Sum.inl (Sum.inl k)))
  | .beta => Sum.inr (Sum.inr (Sum.inl (Sum.inr false)))
  | .gamma => Sum.inr (Sum.inr (Sum.inl (Sum.inr true)))
  | .alphaJ0 c z => Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, z))))
  | .alphaR0 c => Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))

instance (d : ℕ) (hd : 3 ≤ d) (g : Fin d → ℕ) : Fintype (PieceIdx d hd g) :=
  Fintype.ofEquiv
    (((Fin 4 × Fin (d + 1)) ⊕ (Bool × ColClass d hd) ⊕ Bool) ⊕
      (((Fin (d - 2) × ColClass d hd × GBox g) ⊕ (Fin (d - 2) × ColClass d hd × GBox g)) ⊕
        ((Fin (d - 3) ⊕ Bool) ⊕ ((ColClass d hd × GBox g) ⊕ ColClass d hd))))
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl (0, c)) => PieceIdx.oldT0 c
        | Sum.inl (Sum.inl (1, c)) => PieceIdx.oldT1 c
        | Sum.inl (Sum.inl (2, c)) => PieceIdx.oldU0 c
        | Sum.inl (Sum.inl (3, c)) => PieceIdx.oldU1 c
        | Sum.inl (Sum.inr (Sum.inl (false, c))) => PieceIdx.term0 c
        | Sum.inl (Sum.inr (Sum.inl (true, c))) => PieceIdx.term1 c
        | Sum.inl (Sum.inr (Sum.inr false)) => PieceIdx.qId
        | Sum.inl (Sum.inr (Sum.inr true)) => PieceIdx.qRot
        | Sum.inr (Sum.inl (Sum.inl (k, c, z))) => PieceIdx.rj0 k c z
        | Sum.inr (Sum.inl (Sum.inr (k, c, z))) => PieceIdx.rj1 k c z
        | Sum.inr (Sum.inr (Sum.inl (Sum.inl k))) => PieceIdx.qExtra k
        | Sum.inr (Sum.inr (Sum.inl (Sum.inr false))) => PieceIdx.beta
        | Sum.inr (Sum.inr (Sum.inl (Sum.inr true))) => PieceIdx.gamma
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, z)))) => PieceIdx.alphaJ0 c z
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr c))) => PieceIdx.alphaR0 c
      invFun := pieceIdxToSum
      left_inv := fun x => by
        rcases x with (⟨k, c⟩ | ((⟨b, c⟩) | b)) | ((⟨k, c, z⟩ | ⟨k, c, z⟩) | ((k | b) | (⟨c, z⟩ | c)))
        · fin_cases k <;> rfl
        · cases b <;> rfl
        · cases b <;> rfl
        · rfl
        · rfl
        · rfl
        · cases b <;> rfl
        · rfl
        · rfl
      right_inv := fun i => by cases i <;> rfl }

theorem namedMatching_ext {X : Type*} [TopologicalSpace X] {m₁ m₂ : NamedMatching X}
    (hd : m₁.dom = m₂.dom) (hr : m₁.rng = m₂.rng)
    (heq : ∀ (x : X) (h1 : x ∈ m₁.dom.1) (h2 : x ∈ m₂.dom.1),
      (m₁.equiv ⟨x, h1⟩).1 = (m₂.equiv ⟨x, h2⟩).1) : m₁ = m₂ := by
  cases m₁ with
  | mk d1 r1 dj1 eq1 =>
    cases m₂ with
    | mk d2 r2 dj2 eq2 =>
      dsimp only at hd hr heq
      subst hd; subst hr
      congr 1
      ext ⟨x, hx⟩
      exact heq x hx hx

theorem clopenCharge_sum_val_inl {A B Γ : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [AddCommGroup Γ] (μA : ClopenCharge A Γ) (μB : ClopenCharge B Γ)
    (U : {S : Set A // IsClopen S}) :
    (μA.sum μB).val ⟨Sum.inl '' U.1,
      ⟨IsClosedEmbedding.isClosedMap .inl _ U.2.isClosed, IsOpenEmbedding.isOpenMap .inl _ U.2.isOpen⟩⟩ =
      μA.val U := by
  change μA.val ⟨Sum.inl ⁻¹' (Sum.inl '' U.1), _⟩ + μB.val ⟨Sum.inr ⁻¹' (Sum.inl '' U.1), _⟩ = μA.val U
  have h1 : Sum.inl ⁻¹' (Sum.inl '' U.1 : Set (A ⊕ B)) = U.1 := by ext a; simp
  have h2 : Sum.inr ⁻¹' (Sum.inl '' U.1 : Set (A ⊕ B)) = ∅ := by ext b; simp
  rw [μA.val_eq_of_eq _ U.2 h1, (μB.val_eq_of_eq _ isClopen_empty h2).trans μB.empty, add_zero]

theorem clopenCharge_sum_val_inr {A B Γ : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [AddCommGroup Γ] (μA : ClopenCharge A Γ) (μB : ClopenCharge B Γ)
    (U : {S : Set B // IsClopen S}) :
    (μA.sum μB).val ⟨Sum.inr '' U.1,
      ⟨IsClosedEmbedding.isClosedMap .inr _ U.2.isClosed, IsOpenEmbedding.isOpenMap .inr _ U.2.isOpen⟩⟩ =
      μB.val U := by
  change μA.val ⟨Sum.inl ⁻¹' (Sum.inr '' U.1), _⟩ + μB.val ⟨Sum.inr ⁻¹' (Sum.inr '' U.1), _⟩ = μB.val U
  have h1 : Sum.inl ⁻¹' (Sum.inr '' U.1 : Set (A ⊕ B)) = ∅ := by ext a; simp
  have h2 : Sum.inr ⁻¹' (Sum.inr '' U.1 : Set (A ⊕ B)) = U.1 := by ext b; simp
  rw [(μA.val_eq_of_eq _ isClopen_empty h1).trans μA.empty, μB.val_eq_of_eq _ U.2 h2, zero_add]

section ConcreteAssembly

variable {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
variable (aT0 aT1 aU0 aU1 g : Fin d → ℕ)

/-- The four old partial tree spaces `(T₀, T₁, U₀, U₁)`. -/
abbrev SpT0 := FullTree (partialBlockSpec d hd m hm aT0 aT1 g false).visTreeSpec
abbrev SpT1 := FullTree (partialBlockSpec d hd m hm aT0 aT1 g true).visTreeSpec
abbrev SpU0 := FullTree (partialBlockSpec d hd m hm aU0 aU1 g false).kTreeSpec
abbrev SpU1 := FullTree (partialBlockSpec d hd m hm aU0 aU1 g true).kTreeSpec

/-- Pooled old space `(T₀ ⊕ T₁) ⊕ (U₀ ⊕ U₁)`. -/
def OldSpace := (SpT0 hd hm aT0 aT1 g ⊕ SpT1 hd hm aT0 aT1 g) ⊕
  (SpU0 hd hm aU0 aU1 g ⊕ SpU1 hd hm aU0 aU1 g)

instance instTopologicalSpaceOldSpace : TopologicalSpace (OldSpace hd hm aT0 aT1 aU0 aU1 g) :=
  inferInstanceAs (TopologicalSpace ((SpT0 hd hm aT0 aT1 g ⊕ SpT1 hd hm aT0 aT1 g) ⊕
    (SpU0 hd hm aU0 aU1 g ⊕ SpU1 hd hm aU0 aU1 g)))

/-- Pooled terminal set `Θ₀` (on side 0, from `T₀` and `U₀`). -/
def Theta0 :=
  {x : SpT0 hd hm aT0 aT1 g // x ∈ termSetT hd hm aT0 aT1 g false} ⊕
  {x : SpU0 hd hm aU0 aU1 g // x ∈ termSetU hd hm aU0 aU1 g false}

instance instTopologicalSpaceTheta0 : TopologicalSpace (Theta0 hd hm aT0 aT1 aU0 aU1 g) :=
  inferInstanceAs (TopologicalSpace ({x : SpT0 hd hm aT0 aT1 g // x ∈ termSetT hd hm aT0 aT1 g false} ⊕
    {x : SpU0 hd hm aU0 aU1 g // x ∈ termSetU hd hm aU0 aU1 g false}))

/-- Pooled terminal set `Θ₁` (on side 1, from `T₁` and `U₁`). -/
def Theta1 :=
  {x : SpT1 hd hm aT0 aT1 g // x ∈ termSetT hd hm aT0 aT1 g true} ⊕
  {x : SpU1 hd hm aU0 aU1 g // x ∈ termSetU hd hm aU0 aU1 g true}

instance instTopologicalSpaceTheta1 : TopologicalSpace (Theta1 hd hm aT0 aT1 aU0 aU1 g) :=
  inferInstanceAs (TopologicalSpace ({x : SpT1 hd hm aT0 aT1 g // x ∈ termSetT hd hm aT0 aT1 g true} ⊕
    {x : SpU1 hd hm aU0 aU1 g // x ∈ termSetU hd hm aU0 aU1 g true}))

/-- Auxiliary terminal copies `(R₁ ⊕ R₀) ⊕ (J₀ ⊕ J₁)`. -/
def AuxRJ :=
  (Theta0 hd hm aT0 aT1 aU0 aU1 g ⊕ Theta1 hd hm aT0 aT1 aU0 aU1 g) ⊕
  (Theta0 hd hm aT0 aT1 aU0 aU1 g ⊕ Theta1 hd hm aT0 aT1 aU0 aU1 g)

instance instTopologicalSpaceAuxRJ : TopologicalSpace (AuxRJ hd hm aT0 aT1 aU0 aU1 g) :=
  inferInstanceAs (TopologicalSpace ((Theta0 hd hm aT0 aT1 aU0 aU1 g ⊕ Theta1 hd hm aT0 aT1 aU0 aU1 g) ⊕
    (Theta0 hd hm aT0 aT1 aU0 aU1 g ⊕ Theta1 hd hm aT0 aT1 aU0 aU1 g)))

/-- Full §7 vertex space `OldSpace ⊕ (AuxRJ ⊕ (P ⊕ P))` over central Cantor space `P`. -/
abbrev AssembledV (P : Type) :=
  OldSpace hd hm aT0 aT1 aU0 aU1 g ⊕ (AuxRJ hd hm aT0 aT1 aU0 aU1 g ⊕ (P ⊕ P))


end ConcreteAssembly
end Assembly
end Paper3
