import Paper6.MarkLimit
import Paper6.Coding

/-! # The ambient array and its tests (§§4.3, 5.2, 6.1)

Use index k for family k+1. At each site, record the bounded slots of
that family, then all digits of its label. The equations in a row are
imposed before the first marking step. -/

noncomputable section
namespace Paper6.Board
open Classical Set Topology TopologicalSpace Function

def Track (Γ T : Type) := Γ → T

namespace Track
variable {Γ T : Type} [Group Γ] [TopologicalSpace T]

instance : TopologicalSpace (Track Γ T) := inferInstanceAs (TopologicalSpace (Γ → T))
instance [CompactSpace T] : CompactSpace (Track Γ T) := inferInstanceAs (CompactSpace (Γ → T))
instance [T2Space T] : T2Space (Track Γ T) := inferInstanceAs (T2Space (Γ → T))
instance [Countable Γ] [MetrizableSpace T] : MetrizableSpace (Track Γ T) := by
  let _ := metrizableSpaceMetric T
  exact inferInstanceAs (MetrizableSpace (Γ → T))
instance [TotallyDisconnectedSpace T] : TotallyDisconnectedSpace (Track Γ T) :=
  inferInstanceAs (TotallyDisconnectedSpace (Γ → T))

instance : MulAction Γ (Track Γ T) where
  smul g x := fun v => x (g⁻¹ * v)
  one_smul x := funext fun v => congrArg x (by simp)
  mul_smul g h x := funext fun v => congrArg x (by simp [mul_assoc])

omit [Group Γ] in
theorem read (v : Γ) : Continuous (fun x : Track Γ T => x v) := continuous_apply v

instance : ContinuousConstSMul Γ (Track Γ T) :=
  ⟨fun g => continuous_pi fun v => read (g⁻¹ * v)⟩
end Track

structure Format where
  slot : ℕ → Type
  finite : ∀ k, Fintype (slot k)
  C : ℕ → ℕ

attribute [instance] Format.finite

abbrev Ltr (F : Format) (k : ℕ) := F.slot k → Icc (-(F.C k : ℤ)) (F.C k : ℤ)
abbrev Marks (Γ : Type) := ℕ → Track Γ Bool
abbrev Labels (Γ : Type) := ℕ → Track Γ Bits
abbrev Flows (Γ : Type) (F : Format) := ∀ k, Track Γ (Ltr F k)
abbrev Raw (Γ B : Type) (F : Format) := (B × Marks Γ) × Labels Γ × Flows Γ F

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B] {F : Format}

/-- The row equations involve the base and just that row. The slot
endpoint at a witness specifies which coordinates to copy. -/
structure Rules (Γ B : Type) [Group Γ] [TopologicalSpace B] [MulAction Γ B] (F : Format) where
  endAt : B → ∀ k, Γ → F.slot k → Γ
  legal : B → ∀ k, Track Γ (Ltr F k) → Prop
  closed : ∀ k, IsClosed {p : B × Track Γ (Ltr F k) | legal p.1 k p.2}
  shift : ∀ (g : Γ) b k f, legal b k f → legal (g • b) k (g • f)

def marks (M : Marks Γ) (i : ℕ) : Set Γ := {v | M i v = true}

namespace Rules
variable (P : Rules Γ B F)

/-- Stage zero. Marks and labels have no restrictions yet. -/
def space : SubMulAction Γ (Raw Γ B F) where
  carrier := {x | ∀ k, P.legal x.1.1 k (x.2.2 k)}
  smul_mem' := fun g x hx k => P.shift g x.1.1 k _ (hx k)

theorem space_closed : IsClosed (P.space : Set (Raw Γ B F)) := by
  change IsClosed {x : Raw Γ B F | ∀ k, P.legal x.1.1 k (x.2.2 k)}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun k => ?_
  have p : Continuous (fun x : Raw Γ B F => (x.1.1,x.2.2 k)) :=
    continuous_fst.fst.prodMk ((continuous_apply k).comp continuous_snd.snd)
  exact (P.closed k).preimage p

instance [CompactSpace B] : CompactSpace P.space :=
  isCompact_iff_compactSpace.mp P.space_closed.isCompact

def scan (k : ℕ) (f : Ltr F k) (c : Bits) (j : ℕ) : ℤ :=
  if h : j < Fintype.card (F.slot k) then (f ((Fintype.equivFin _).symm ⟨j,h⟩)).val
  else (c (j - Fintype.card (F.slot k))).toNat

theorem scan_inj {k : ℕ} {f g : Ltr F k} {c d : Bits}
    (e : scan k f c = scan k g d) : f = g ∧ c = d := by
  constructor
  · funext i
    have eq := congrFun e ((Fintype.equivFin _ i).val)
    apply Subtype.ext
    simpa [scan] using eq
  · funext j
    have eq := congrFun e (j + Fintype.card (F.slot k))
    simp [scan] at eq
    cases hc : c j <;> cases hd : d j <;> simp_all

def readings : Readings Γ B P.space where
  base x := x.val.1.1
  mark x := marks x.val.1.2
  row x k v := scan k (x.val.2.2 k v) (x.val.2.1 k v)

theorem eq_mark (g : Γ) (x : P.space) (i : ℕ) (v : Γ) :
    v ∈ P.readings.mark (g • x) i ↔ g⁻¹ * v ∈ P.readings.mark x i := Iff.rfl

theorem eq_row (g : Γ) (x : P.space) (k : ℕ) (v : Γ) :
    P.readings.row (g⁻¹ • x) k v = P.readings.row x k (g*v) := by
  change P.readings.row x k (g⁻¹⁻¹*v) = _
  rw [inv_inv]

theorem cm (i : ℕ) (v : Γ) : IsClopen {x | v ∈ P.readings.mark x i} :=
  (isClopen_discrete ({true} : Set Bool)).preimage
    ((Track.read v).comp ((continuous_apply i).comp continuous_subtypeVal.fst.snd))

theorem label_cont (k : ℕ) (v : Γ) :
    Continuous (fun x : P.space => x.val.2.1 k v) :=
  (Track.read v).comp ((continuous_apply k).comp continuous_subtypeVal.snd.fst)

theorem flow_cont (k : ℕ) (v : Γ) :
    Continuous (fun x : P.space => x.val.2.2 k v) :=
  (Track.read v).comp ((continuous_apply k).comp continuous_subtypeVal.snd.snd)

theorem observed (p : Probe Γ) : Continuous (fun x => P.readings.observe x p) := by
  rcases p with ⟨v,k,(_|j)⟩
  · have h : Continuous (fun x : P.space => x.val.1.2 k v) :=
      (Track.read v).comp ((continuous_apply k).comp continuous_subtypeVal.fst.snd)
    refine ((continuous_of_discreteTopology (f := fun b : Bool => if b = true then (1 : ℤ) else 0)).comp h).congr ?_
    intro x
    cases hx : x.val.1.2 k v <;> simp [Readings.observe,readings,marks,hx]
  simp only [Readings.observe,readings,scan]
  by_cases h : j < Fintype.card (F.slot k)
  · simp only [dite_eq_left h]
    exact continuous_subtypeVal.comp ((continuous_apply _).comp (P.flow_cont k v))
  simp only [dite_eq_right h]
  exact (continuous_of_discreteTopology (f := fun b : Bool => (b.toNat : ℤ))).comp
    ((continuous_apply _).comp (P.label_cont k v))

theorem recorded : Injective P.readings.record := by
  intro x y h
  obtain ⟨b,o⟩ := Prod.mk.inj h
  have both (k v) : x.val.2.2 k v = y.val.2.2 k v ∧ x.val.2.1 k v = y.val.2.1 k v :=
    scan_inj (funext fun j => congrFun o (v,k,some j))
  refine Subtype.ext (Prod.ext (Prod.ext b ?_) (Prod.ext ?_ ?_))
  · funext i v
    have eq := congrFun o (v,i,none)
    cases hx : x.val.1.2 i v <;> cases hy : y.val.1.2 i v <;>
      simp_all [Readings.observe,readings,marks]
  · exact funext fun k => funext fun v => (both k v).2
  · exact funext fun k => funext fun v => (both k v).1

/-- The scheduled cylinder coordinates induce exactly the subspace topology. -/
theorem obs [CompactSpace B] [T2Space B] : IsInducing P.readings.record :=
  (Continuous.isClosedEmbedding
    (continuous_subtypeVal.fst.fst.prodMk (continuous_pi P.observed)) P.recorded).isInducing

end Rules
end Paper6.Board
