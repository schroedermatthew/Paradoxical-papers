import Paper6.LiftActualEnds

/-! # The compact space of bit arrays (§10.1)

Each equation of the end condition involves only the finitely many
neighbors of one vertex. Relate this description to the compact whole
space used in Paper 5, Lemma 7. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Grove
open scoped Paper5.Grove

variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L)
local notation "W" => V Γ L
local notation "A" => X × (W → W → ℤ)

def bitSpace : Set A := {z | F.Balanced z.1 z.2}

theorem bit_space_closed : IsClosed (bitSpace F) := by
  have val (v w : W) : Continuous fun z : A => z.2 v w :=
    (continuous_apply w).comp ((continuous_apply v).comp continuous_snd)
  have absent (v w : W) : IsClosed {z : A | F.edge z.1 v w ∨ z.2 v w = 0} :=
    ((F.cl v w).isClosed.preimage continuous_fst).union
      (isClosed_eq (val v w) continuous_const)
  have eq (v : W) : IsClosed {z : A | ∑ w ∈ F.nbr v, (z.2 v w - z.2 w v) = F.r z.1 v} :=
    isClosed_eq (continuous_finsetSum _ fun w _ => (val v w).sub (val w v))
      ((F.rank v).continuous.comp continuous_fst)
  have bits (v w : W) : IsClosed {z : A | z.2 v w = 0 ∨ z.2 v w = 1} :=
    (isClosed_eq (val v w) continuous_const).union (isClosed_eq (val v w) continuous_const)
  have e : bitSpace F = {z : A | (∀ v w, z.2 v w = 0 ∨ z.2 v w = 1) ∧
      (∀ v w, F.edge z.1 v w ∨ z.2 v w = 0) ∧
      (∀ v, ∑ w ∈ F.nbr v, (z.2 v w - z.2 w v) = F.r z.1 v)} := by
    ext z
    exact ⟨fun hz => ⟨hz.bits,fun v w => or_iff_not_imp_left.mpr (hz.absent v w),hz.eqn⟩,
      fun hz => ⟨hz.1,fun v w h => (hz.2.1 v w).resolve_left h,hz.2.2⟩⟩
  rw [e]
  simp only [Set.ofPred_forall,Set.ofPred_and]
  exact (isClosed_iInter fun v => isClosed_iInter (bits v)).inter
    ((isClosed_iInter fun v => isClosed_iInter (absent v)).inter (isClosed_iInter eq))

theorem bit_space_compact [CompactSpace X] : IsCompact (bitSpace F) := by
  let C : Set ℤ := {0,1}
  have hc : IsCompact C := ((Set.finite_singleton _).insert _).isCompact
  refine (isCompact_univ.prod (isCompact_pi_infinite fun _ : W =>
    isCompact_pi_infinite fun _ : W => hc)).of_isClosed_subset (bit_space_closed F) ?_
  exact fun z h => ⟨Set.mem_univ _,fun v w => h.bits v w⟩

def toBits : C(F.Whole,bitSpace F) where
  toFun z := ⟨(z.val.val.1,fun v w => F.bit (v,w) z.val),whole_balanced F z⟩
  continuous_toFun := ((F.stopProj.continuous.comp F.includeWhole.continuous).prodMk
    (continuous_pi fun v => continuous_pi fun w =>
      (F.bit (v,w)).continuous.comp F.includeWhole.continuous)).subtype_mk _

theorem bit_to_side (z : F.Whole) (v w : W) :
    z.val.val.2 v = some w ↔
      F.Points z.val.val.1 (fun i j => F.bit (i,j) z.val) v w := by
  have e := z.val.property v
  by_cases a : F.edge z.val.val.1 v w
  · simp [Family.Points,a,F.asymm a,F.bit_apply]
  by_cases b : F.edge z.val.val.1 w v
  · rw [e.2 w (.inr b)]
    simp [Family.Points,a,b,F.bit_apply]
  have none : z.val.val.2 v ≠ some w := fun h => (e.1 w h).elim a b
  simp [Family.Points,a,b,none]

theorem bits_bijective : Function.Bijective (toBits F) := by
  constructor
  · intro z y e
    have base : z.val.val.1 = y.val.val.1 := congrArg (fun t => t.val.1) e
    have arr : (fun i j => F.bit (i,j) z.val) = (fun i j => F.bit (i,j) y.val) :=
      congrArg (fun t => t.val.2) e
    refine Subtype.ext (Subtype.ext (Prod.ext base (funext fun v => ?_)))
    have iff (w) : z.val.val.2 v = some w ↔ y.val.val.2 v = some w := by
      rw [bit_to_side,bit_to_side,base,arr]
    exact Option.ext iff
  rintro ⟨⟨x,p⟩,hp⟩
  obtain ⟨z,hx,he⟩ := (show F.Balanced x p from hp).realize
  exact ⟨z,Subtype.ext (Prod.ext hx (funext fun v => funext (he v)))⟩

/-- The two concrete models of Ω carry the same topology. -/
def bitHomeo [CompactSpace X] [T2Space X] : F.Whole ≃ₜ bitSpace F :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (toBits F) (bits_bijective F))
    (toBits F).continuous

end Paper6.Lift
