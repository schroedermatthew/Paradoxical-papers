import Paper11.LemmaSix
import Paper11.Links
import Paper11.TreeCharges

/-!
# Paper 11: the vertices of the forest `Y` (Sections 7.1, 7.2 and 9.2)

The vertex space is the disjoint union of the following pieces.

* `old i`: the marked trees of the forest `i`, times `P`.
* `xx i s`: a copy on side `s` of the terminals of the forest `i`, times `P`. In the text `xx i (!i)` is `R_{1-i}` and `xx i i` is `J_i`.
* `ss s`: a copy on side `s` of the space `S` of Lemma 6. The factor `Q` is the set of all unmarked terminals of the forest 0, so the spaces `S_{c,z}` of the
  cells are treated together; the mass of the point `(C_n, j)` is `χ(r(n)) / d` and the mass of `Q` is `d`.
* `kk s`: `L + 1` layers, each a copy of `P`, on side `s`. For `L = 0` this is `K_s`. The extra layers are used in Section 9.

Every piece has a pair of a mass with values in the field `K` and a charge with values in `Γ`. We compute the values of the pieces.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

/-- The number of the slice `n` divided by `d`, as the mass of each point of the cycle `n`. -/
noncomputable def Par.weights (p : Par) : Weights where
  m n := χ p.d (markNo n) / p.d
  pos n := div_pos (χ_pos p.one_le_d _) (by exact_mod_cast p.one_le_d)
  M₀ := 1
  M₁ := (bracket p.d / 2 + p.d) / p.d
  hasSum_zero := by
    have hd : (p.d : ℝ) ≠ 0 := by have := p.one_le_d; positivity
    have h := (hasSum_slices p.one_le_d).1.div_const (p.d : ℝ)
    rw [div_self hd] at h
    convert h using 1
    · funext n; push_cast; rfl
    · simp
  hasSum_one := by
    have h := (hasSum_slices p.one_le_d).2.1.div_const (p.d : ℝ)
    convert h using 1
    · funext n; push_cast; ring
    · push_cast; rfl

namespace Par

variable (p : Par) (i : Bool)

/-- The marked terminals of the forest `i`. -/
abbrev Th := {q : (p.kind i).H // Kind.forget q ∈ (p.kind i).terminals}

/-- The unmarked terminals of the forest `i`. -/
abbrev Qu := {x : (p.kind i).T // x ∈ (p.kind i).terminals}

instance : CompactSpace (p.kind i).H := Kind.instCompactH
instance : SecondCountableTopology (p.kind i).H := Kind.instCountableH
instance : TotallyDisconnectedSpace (p.kind i).H := Kind.instDisconnectedH
instance : T2Space (p.kind i).H := Kind.instHausdorffH

theorem isClopen_th : IsClopen {q : (p.kind i).H | Kind.forget q ∈ (p.kind i).terminals} := Kind.isClopen_terminals.preimage Kind.continuous_forget

instance : CompactSpace (p.Th i) := isCompact_iff_compactSpace.1 (p.isClopen_th i).1.isCompact
instance : CompactSpace (p.Qu i) := isCompact_iff_compactSpace.1 (Kind.isClopen_terminals (K := p.kind i)).1.isCompact
instance : T2Space (p.Qu i) := inferInstanceAs (T2Space {x : (p.kind i).T // x ∈ (p.kind i).terminals})
instance : SecondCountableTopology (p.Th i) := TreeSpec.subtype_secondCountable _
instance : SecondCountableTopology (p.Qu i) := TreeSpec.subtype_secondCountable _

end Par

/-- The pieces of the space. -/
inductive Pc
  | old (i : Bool)
  | xx (i s : Bool)
  | ss (s : Bool)
  | kk (s : Bool)
  deriving DecidableEq, Fintype

/-- The objects that are fixed before the forests are joined: the space `P` of Lemma 3 with a point in it, the number `L` of the extra layers, and a partition of
the layers into finitely many clopen pieces with colors for the edges inside each piece. In Section 7 there is one layer and one piece. -/
structure Frame (p : Par) where
  B : Base p.Fam
  p₀ : B.P
  L : ℕ
  /-- the names of the pieces -/
  Pe : Type
  finite_Pe : Finite Pe
  pc : Fin (L + 1) × B.P → Pe
  pc_lc : IsLocallyConstant pc
  pc_layer : ∀ x y, pc x = pc y → x.1 = y.1
  /-- the colors of the identity and of the further maps on a piece -/
  pal : Pe → Fin (p.d - 2) → Fin (p.d + 1)
  pal_inj : ∀ a, Injective (pal a)
  pal_star : ∀ a j, pal a j ≠ cStar p.d
  pal_three : ∀ x j, x.1 = 0 → pal (pc x) j ≠ p.three

namespace Frame

variable {p : Par} (S : Frame p)

/-- The space of one piece. -/
abbrev Car : Pc → Type
  | .old i => (p.kind i).H × S.B.P
  | .xx i _ => p.Th i × S.B.P
  | .ss _ => SSpace S.B (p.Qu false)
  | .kk _ => Fin (S.L + 1) × S.B.P

instance : Finite S.Pe := S.finite_Pe

instance : ∀ a, TopologicalSpace (S.Car a)
  | .old i => inferInstanceAs (TopologicalSpace ((p.kind i).H × S.B.P))
  | .xx i _ => inferInstanceAs (TopologicalSpace (p.Th i × S.B.P))
  | .ss _ => inferInstanceAs (TopologicalSpace (SSpace S.B (p.Qu false)))
  | .kk _ => inferInstanceAs (TopologicalSpace (Fin (S.L + 1) × S.B.P))

instance : ∀ a, CompactSpace (S.Car a)
  | .old i => inferInstanceAs (CompactSpace ((p.kind i).H × S.B.P))
  | .xx i _ => inferInstanceAs (CompactSpace (p.Th i × S.B.P))
  | .ss _ => inferInstanceAs (CompactSpace (SSpace S.B (p.Qu false)))
  | .kk _ => inferInstanceAs (CompactSpace (Fin (S.L + 1) × S.B.P))

instance : ∀ a, T2Space (S.Car a)
  | .old i => inferInstanceAs (T2Space ((p.kind i).H × S.B.P))
  | .xx i _ => inferInstanceAs (T2Space (p.Th i × S.B.P))
  | .ss _ => inferInstanceAs (T2Space (SSpace S.B (p.Qu false)))
  | .kk _ => inferInstanceAs (T2Space (Fin (S.L + 1) × S.B.P))

instance : ∀ a, SecondCountableTopology (S.Car a)
  | .old i => inferInstanceAs (SecondCountableTopology ((p.kind i).H × S.B.P))
  | .xx i _ => inferInstanceAs (SecondCountableTopology (p.Th i × S.B.P))
  | .ss _ => inferInstanceAs (SecondCountableTopology (SSpace S.B (p.Qu false)))
  | .kk _ => inferInstanceAs (SecondCountableTopology (Fin (S.L + 1) × S.B.P))

instance : ∀ a, TotallyDisconnectedSpace (S.Car a)
  | .old i => inferInstanceAs (TotallyDisconnectedSpace ((p.kind i).H × S.B.P))
  | .xx i _ => inferInstanceAs (TotallyDisconnectedSpace (p.Th i × S.B.P))
  | .ss _ => inferInstanceAs (TotallyDisconnectedSpace (SSpace S.B (p.Qu false)))
  | .kk _ => inferInstanceAs (TotallyDisconnectedSpace (Fin (S.L + 1) × S.B.P))

/-- **The vertex space** of the forest `Y`. -/
abbrev Y := Σ a : Pc, S.Car a

/-- The old part. -/
def old (i : Bool) : (p.kind i).H × S.B.P → S.Y := fun x => ⟨Pc.old i, x⟩
/-- The copies of the terminals. -/
def xx (i s : Bool) : p.Th i × S.B.P → S.Y := fun x => ⟨Pc.xx i s, x⟩
/-- The copies of the space `S`. -/
def ss (s : Bool) : SSpace S.B (p.Qu false) → S.Y := fun x => ⟨Pc.ss s, x⟩
/-- The layers. -/
def kk (s : Bool) : Fin (S.L + 1) × S.B.P → S.Y := fun x => ⟨Pc.kk s, x⟩

theorem emb_old (i : Bool) : ClopenEmb (S.old i) := ClopenEmb.sigmaMk (A := S.Car) (Pc.old i)
theorem emb_xx (i s : Bool) : ClopenEmb (S.xx i s) := ClopenEmb.sigmaMk (A := S.Car) (Pc.xx i s)
theorem emb_ss (s : Bool) : ClopenEmb (S.ss s) := ClopenEmb.sigmaMk (A := S.Car) (Pc.ss s)
theorem emb_kk (s : Bool) : ClopenEmb (S.kk s) := ClopenEmb.sigmaMk (A := S.Car) (Pc.kk s)

/-- The four kinds of vertices. -/
theorem cases_Y (y : S.Y) : (∃ i q, y = S.old i q) ∨ (∃ i s q, y = S.xx i s q) ∨ (∃ s u, y = S.ss s u) ∨ ∃ s w, y = S.kk s w := by
  rcases y with ⟨a, x⟩
  rcases a with i | ⟨i, s⟩ | s | s
  · exact Or.inl ⟨i, x, rfl⟩
  · exact Or.inr (Or.inl ⟨i, s, x, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s, x, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s, x, rfl⟩))

/-! ### The charges of the pieces -/

/-- The values: a mass in the field and a charge. -/
abbrev Val := S.B.K × (p.Fam → ℚ)

/-- The initial charge on the forest 0, and zero on the forest 1. -/
noncomputable def start : ∀ i, Charge (p.kind i).T (p.Fam → ℚ)
  | false => p.init
  | true => 0

/-- The mass on the old part `i`. -/
noncomputable def oldMass (i : Bool) : Charge ((p.kind i).H × S.B.P) S.B.K := massProd (p.treeMass i) S.B.ν

/-- The charge on the old part `i`: the initial charge at the point `p₀`, on the trees with infinite marks, and a product term. -/
noncomputable def oldCharge (i : Bool) : Charge ((p.kind i).H × S.B.P) (p.Fam → ℚ) :=
  Charge.push (f := fun x : (p.kind i).T => (Kind.inf x, S.p₀)) (Kind.continuous_inf.prodMk continuous_const) (start i) +
    chargeProd (p.treeMass i) (S.B.μ 0)

/-- The pair on the old part. -/
noncomputable def oldPair (i : Bool) : Charge ((p.kind i).H × S.B.P) S.Val := (S.oldMass i).pair (S.oldCharge i)

/-- The inclusion of the terminals. -/
def incl (i : Bool) : p.Th i × S.B.P → (p.kind i).H × S.B.P := Prod.map Subtype.val id

theorem emb_incl (i : Bool) : ClopenEmb (S.incl i) := (ClopenEmb.subtypeVal (p.isClopen_th i)).prodMap_id

/-- The pair on a copy of the terminals. -/
noncomputable def xxPair (i : Bool) : Charge (p.Th i × S.B.P) S.Val :=
  (S.oldPair i).pull (S.emb_incl i).inj fun _ hU => (S.emb_incl i).isClopen_image hU

/-- The mass on the unmarked terminals of the forest 0. -/
noncomputable def quMass (p : Par) (i : Bool) : Charge (p.Qu i) ℚ := (p.baseCharge i).pull (ClopenEmb.subtypeVal Kind.isClopen_terminals).inj
  fun _ hU => (ClopenEmb.subtypeVal Kind.isClopen_terminals).isClopen_image hU

/-- The initial charge on the unmarked terminals of the forest 0. -/
noncomputable def quInit (p : Par) : Charge (p.Qu false) (p.Fam → ℚ) := p.init.pull (ClopenEmb.subtypeVal Kind.isClopen_terminals).inj
  fun _ hU => (ClopenEmb.subtypeVal Kind.isClopen_terminals).isClopen_image hU

/-- The pair of Lemma 6. -/
noncomputable def ssPair : Charge (SSpace S.B (p.Qu false)) S.Val :=
  (SSpace.mass S.B p.weights (quMass p false)).pair (SSpace.charge p.weights (quMass p false) (quInit p) S.p₀)

/-- The pair on one layer: `Σ_d` times the mass of `P`, and a charge with the total `-d 1`. -/
noncomputable def layerPair : Charge S.B.P S.Val :=
  (S.B.ν.map (AddMonoidHom.mulLeft (bracket p.d : S.B.K))).pair (S.B.μ (-(p.d : ℚ) • p.one))

/-- The pair on the layers. -/
noncomputable def kkPair : Charge (Fin (S.L + 1) × S.B.P) S.Val :=
  Charge.sum fun l => S.layerPair.push (f := Prod.mk l) (Continuous.prodMk_right l)

/-- The pair on each piece. -/
noncomputable def pieces : ∀ a, Charge (S.Car a) S.Val
  | .old i => S.oldPair i
  | .xx i _ => S.xxPair i
  | .ss _ => S.ssPair
  | .kk _ => S.kkPair

/-- **The pair `(ν, μ)`** on the vertex space. -/
noncomputable def κ : Charge S.Y S.Val := Charge.sigma S.pieces

theorem κ_old (i : Bool) (U : Set ((p.kind i).H × S.B.P)) : S.κ (S.old i '' U) = S.oldPair i U := Charge.sigma_image S.pieces (Pc.old i) U
theorem κ_xx (i s : Bool) (U : Set (p.Th i × S.B.P)) : S.κ (S.xx i s '' U) = S.xxPair i U := Charge.sigma_image S.pieces (Pc.xx i s) U
theorem κ_ss (s : Bool) (U : Set (SSpace S.B (p.Qu false))) : S.κ (S.ss s '' U) = S.ssPair U := Charge.sigma_image S.pieces (Pc.ss s) U
theorem κ_kk (s : Bool) (U : Set (Fin (S.L + 1) × S.B.P)) : S.κ (S.kk s '' U) = S.kkPair U := Charge.sigma_image S.pieces (Pc.kk s) U

end Frame

end Paper11
