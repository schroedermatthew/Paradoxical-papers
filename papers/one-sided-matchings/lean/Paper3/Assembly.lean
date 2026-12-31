import Paper3.AssemblyDoubleCount

/-!
# Paper 3, §7: Existence of the assembled Cantor forest (`exists_assembledForest`)
-/

noncomputable section
open Classical Filter Topology
open Paper3.TreeSpec Paper3.BlockTreeSpec Paper3.PartialForests Paper3.TreeMarkov
open Paper3.Charges Paper3.MinimalCenter Paper3.BaireCompletion Paper3.TableAlgebra

namespace Paper3
namespace Assembly

section ConcreteAssemblyProof

variable {d m : ℕ} [NeZero d] (hd : 3 ≤ d) (hm : 1 ≤ m)
variable (aT0 aT1 aU0 aU1 g : Fin d → ℕ)

/-- **Main §7 Theorem**: Constructs the complete `AssembledForest` for any parameters
`(d ≥ 3, m ≥ 1, aT0, aT1, aU0, aU1, g)`. -/
theorem exists_assembledForest :
    Nonempty (AssembledForest hd hm aT0 aT1 aU0 aU1 g) := by
  obtain ⟨B⟩ := exists_matchBundle hd hm aT0 aT1 aU0 aU1 g
  let P := B.C.P
  let _ : TopologicalSpace P := B.C.topP
  let G := assembledG hd hm aT0 aT1 aU0 aU1 g B
  let pieces := assembledPieces hd hm aT0 aT1 aU0 aU1 g B
  let newMatch := B.newMatch
  have hrng_term1 := assembledPieces_rng_term1 hd hm aT0 aT1 aU0 aU1 g B
  have hForest : G.IsForest := colorGraphOfPieces_isForest _ _ _ _ _ _ _ _ _ _
  have hRegular : G.Regular d := colorGraphOfPieces_regular _ _ _ _ _ _ _ _ _ _
    (assembled_regular_side0 hd hm aT0 aT1 aU0 aU1 g B)
    (assembled_regular_side1 hd hm aT0 aT1 aU0 aU1 g B)
  have hMinimal : G.Minimal := assembled_minimal hd hm aT0 aT1 aU0 aU1 g B
  have hNoProb : ¬ G.HasInvariantProb := assembled_noProb hd hm aT0 aT1 aU0 aU1 g B
  have hDoubleCount := fun {k : ℕ} ℓ hv hl hp =>
    assembled_doubleCount hd hm aT0 aT1 aU0 aU1 g B (k := k) ℓ hv hl hp
  have hterm0_edge := assembled_term0_edge hd hm aT0 aT1 aU0 aU1 g B
  have hterm1_edge := assembled_term1_edge hd hm aT0 aT1 aU0 aU1 g B
  have hqId_edge := assembled_qId_edge hd hm aT0 aT1 aU0 aU1 g B
  have hbeta_edge := assembled_beta_edge hd hm aT0 aT1 aU0 aU1 g B
  have hgamma_edge := assembled_gamma_edge hd hm aT0 aT1 aU0 aU1 g B
  have holdT0_turn := assembled_oldT0_turn hd hm aT0 aT1 aU0 aU1 g B
  have holdT1_turn := assembled_oldT1_turn hd hm aT0 aT1 aU0 aU1 g B
  have holdU0_turn := assembled_oldU0_turn hd hm aT0 aT1 aU0 aU1 g B
  have holdU1_turn := assembled_oldU1_turn hd hm aT0 aT1 aU0 aU1 g B
  -- Step 10: Package into `AssembledForest`!
  refine ⟨⟨P, B.C.hPC, B.C.L_Q, G, rfl, B.C.hVC, hForest, hRegular, hMinimal, hNoProb,
    xStarPt hd hm aT0 aT1 aU0 aU1 g, hDoubleCount,
    fun c z => (newMatch (NewIdx.rj0 ⟨0, by omega⟩ c z)).equiv,
    fun c z => (newMatch (NewIdx.rj1 ⟨0, by omega⟩ c z)).equiv,
    (newMatch NewIdx.beta).equiv,
    (newMatch NewIdx.gamma).equiv,
    fun c z => (newMatch (NewIdx.alpha c z)).equiv,
    ?_, fun x c hx => (holdT0_turn x c hx).2,
    ?_, fun x c hx => (holdT1_turn x c hx).2,
    ?_, fun x c hx => (holdU0_turn x c hx).2,
    ?_, fun x c hx => (holdU1_turn x c hx).2,
    hterm0_edge, hterm1_edge, hqId_edge, hbeta_edge, hgamma_edge,
    fun c z x hx => ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.rj0 ⟨0, by omega⟩ c z, rfl, Or.inl hx⟩,
      assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.rj0 ⟨0, by omega⟩ c z) hx⟩,
    fun c z x hx => ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.rj1 ⟨0, by omega⟩ c z, rfl, Or.inl hx⟩,
      assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.rj1 ⟨0, by omega⟩ c z) hx⟩,
    fun c z x hx => ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.alphaJ0 c z, rfl, Or.inl hx⟩,
      assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.alphaJ0 c z) hx⟩,
    fun c x hx => ⟨(assembledG_active_iff ..).mpr ⟨PieceIdx.alphaR0 c, rfl, Or.inl hx⟩,
      assembledG_turn_dom hd hm aT0 aT1 aU0 aU1 g B (PieceIdx.alphaR0 c) hx⟩⟩⟩
  · -- `oldT0_active`
    intro x c
    refine (assembledG_active_iff hd hm aT0 aT1 aU0 aU1 g B c _).trans ?_
    constructor
    · rintro ⟨p, rfl, hdom | hrng⟩
      · cases p <;> dsimp only [pieces, assembledPieces] at hdom
        · rcases hdom with ⟨a, ⟨ha, _⟩, hEq⟩; left; exact (embT0 ..).inj hEq ▸ ha
        · rcases hdom with ⟨_, _, h⟩; cases h
        · rcases hdom with ⟨_, _, h⟩; cases h
        · rcases hdom with ⟨_, _, h⟩; cases h
        · rcases hdom with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hc, hEq⟩
          · have := (embT0 ..).inj hEq; subst this; right; exact ⟨ha, hc⟩
          · cases hEq
        all_goals first | (rcases hdom with ⟨_, _, h⟩; cases h) | (rcases hdom with ⟨_, h⟩; cases h)
      · cases p with
        | oldT0 c' =>
          rcases (pieces (PieceIdx.oldT0 c')).rng_sub hrng with ⟨a, ⟨ha, _⟩, hEq⟩
          left; exact (embT0 ..).inj hEq ▸ ha
        | _ =>
          have hsub := (pieces _).rng_sub hrng
          first
          | (rcases hsub with ⟨_, _, h⟩; cases h)
          | (rcases hsub with ⟨t, _, h⟩; change _ ⊕ _ at t; rcases t with _ | _ <;> cases h)
          | exact hsub.elim (fun ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
          | (rcases hsub with ⟨_, h⟩; cases h)
    · rintro (hact | ⟨hx, hc⟩)
      · exact (assembledG_active_iff ..).mp (holdT0_turn x c hact).1
      · let c₀ : ColClass d hd := ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨x, hx⟩),
          (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨x, hx⟩)).1⟩
        exact ⟨PieceIdx.term0 c₀, hc, Or.inl ⟨Sum.inl ⟨x, hx⟩, rfl, rfl⟩⟩
  · -- `oldT1_active`
    intro x c
    refine (assembledG_active_iff hd hm aT0 aT1 aU0 aU1 g B c _).trans ?_
    constructor
    · rintro ⟨p, rfl, hdom | hrng⟩
      · cases p <;> dsimp only [pieces, assembledPieces] at hdom
        · rcases hdom with ⟨_, _, h⟩; cases h
        · rcases hdom with ⟨a, ⟨ha, _⟩, hEq⟩; left; exact (embT1 ..).inj hEq ▸ ha
        · rcases hdom with ⟨_, _, h⟩; cases h
        · rcases hdom with ⟨_, _, h⟩; cases h
        · rcases hdom with ⟨(⟨_, _⟩ | ⟨_, _⟩), _, h⟩ <;> cases h
        all_goals first | (rcases hdom with ⟨_, _, h⟩; cases h) | (rcases hdom with ⟨_, h⟩; cases h)
      · cases p with
        | oldT1 c' =>
          rcases (pieces (PieceIdx.oldT1 c')).rng_sub hrng with ⟨a, ⟨ha, _⟩, hEq⟩
          left; exact (embT1 ..).inj hEq ▸ ha
        | term1 c' =>
          rw [hrng_term1 c'] at hrng
          rcases hrng with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hc, hEq⟩
          · have := (embT1 ..).inj hEq; subst this; right; exact ⟨ha, hc⟩
          · cases hEq
        | _ =>
          have hsub := (pieces _).rng_sub hrng
          first
          | (rcases hsub with ⟨_, _, h⟩; cases h)
          | exact hsub.elim (fun ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
          | (rcases hsub with ⟨_, h⟩; cases h)
    · rintro (hact | ⟨hx, hc⟩)
      · exact (assembledG_active_iff ..).mp (holdT1_turn x c hact).1
      · let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨x, hx⟩),
          (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inl ⟨x, hx⟩)).1⟩
        exact ⟨PieceIdx.term1 c₀, hc, Or.inr (by rw [hrng_term1 c₀]; exact ⟨Sum.inl ⟨x, hx⟩, rfl, rfl⟩)⟩
  · -- `oldU0_active`
    intro x c
    refine (assembledG_active_iff hd hm aT0 aT1 aU0 aU1 g B c _).trans ?_
    constructor
    · rintro ⟨p, rfl, hdom | hrng⟩
      · cases p <;> dsimp only [pieces, assembledPieces] at hdom
        · rcases hdom with ⟨_, _, h⟩; cases h
        · rcases hdom with ⟨_, _, h⟩; cases h
        · rcases hdom with ⟨a, ⟨ha, _⟩, hEq⟩; left; exact (embU0 ..).inj hEq ▸ ha
        · rcases hdom with ⟨_, _, h⟩; cases h
        · rcases hdom with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hc, hEq⟩
          · cases hEq
          · have := (embU0 ..).inj hEq; subst this; right; exact ⟨ha, hc⟩
        all_goals first | (rcases hdom with ⟨_, _, h⟩; cases h) | (rcases hdom with ⟨_, h⟩; cases h)
      · cases p with
        | oldU0 c' =>
          rcases (pieces (PieceIdx.oldU0 c')).rng_sub hrng with ⟨a, ⟨ha, _⟩, hEq⟩
          left; exact (embU0 ..).inj hEq ▸ ha
        | _ =>
          have hsub := (pieces _).rng_sub hrng
          first
          | (rcases hsub with ⟨_, _, h⟩; cases h)
          | (rcases hsub with ⟨t, _, h⟩; change _ ⊕ _ at t; rcases t with _ | _ <;> cases h)
          | exact hsub.elim (fun ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
          | (rcases hsub with ⟨_, h⟩; cases h)
    · rintro (hact | ⟨hx, hc⟩)
      · exact (assembledG_active_iff ..).mp (holdU0_turn x c hact).1
      · let c₀ : ColClass d hd := ⟨theta0Color hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨x, hx⟩),
          (theta0Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨x, hx⟩)).1⟩
        exact ⟨PieceIdx.term0 c₀, hc, Or.inl ⟨Sum.inr ⟨x, hx⟩, rfl, rfl⟩⟩
  · -- `oldU1_active`
    intro x c
    refine (assembledG_active_iff hd hm aT0 aT1 aU0 aU1 g B c _).trans ?_
    constructor
    · rintro ⟨p, rfl, hdom | hrng⟩
      · cases p <;> dsimp only [pieces, assembledPieces] at hdom
        · rcases hdom with ⟨_, _, h⟩; cases h
        · rcases hdom with ⟨_, _, h⟩; cases h
        · rcases hdom with ⟨_, _, h⟩; cases h
        · rcases hdom with ⟨a, ⟨ha, _⟩, hEq⟩; left; exact (embU1 ..).inj hEq ▸ ha
        · rcases hdom with ⟨(⟨_, _⟩ | ⟨_, _⟩), _, h⟩ <;> cases h
        all_goals first | (rcases hdom with ⟨_, _, h⟩; cases h) | (rcases hdom with ⟨_, h⟩; cases h)
      · cases p with
        | oldU1 c' =>
          rcases (pieces (PieceIdx.oldU1 c')).rng_sub hrng with ⟨a, ⟨ha, _⟩, hEq⟩
          left; exact (embU1 ..).inj hEq ▸ ha
        | term1 c' =>
          rw [hrng_term1 c'] at hrng
          rcases hrng with ⟨(⟨a, ha⟩ | ⟨a, ha⟩), hc, hEq⟩
          · cases hEq
          · have := (embU1 ..).inj hEq; subst this; right; exact ⟨ha, hc⟩
        | _ =>
          have hsub := (pieces _).rng_sub hrng
          first
          | (rcases hsub with ⟨_, _, h⟩; cases h)
          | exact hsub.elim (fun ⟨_, h⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
          | (rcases hsub with ⟨_, h⟩; cases h)
    · rintro (hact | ⟨hx, hc⟩)
      · exact (assembledG_active_iff ..).mp (holdU1_turn x c hact).1
      · let c₀ : ColClass d hd := ⟨theta1Color hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨x, hx⟩),
          (theta1Color_spec hd hm aT0 aT1 aU0 aU1 g (Sum.inr ⟨x, hx⟩)).1⟩
        exact ⟨PieceIdx.term1 c₀, hc, Or.inr (by rw [hrng_term1 c₀]; exact ⟨Sum.inr ⟨x, hx⟩, rfl, rfl⟩)⟩

end ConcreteAssemblyProof

end Assembly
end Paper3
