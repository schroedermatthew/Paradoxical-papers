import Paper3.Loads

/-!
# Paper 3, §2.2: Borel Cantor–Bernstein (`B(G) = B₀(G) ∩ B₁(G)`)

Let `f` cover side 0 and `g` cover side 1 on `k` copies. Write `X` and `Y` for the copies of the two
sides. A set of copies is given by its `k` slices in `V`.
- `cbSet`: the set `D = ⋃ n, (gf)^n(X \ g(Y))`. `mem_cbSet_iff`: `D = (X \ g(Y)) ⊔ gf(D)`.
- `isPerfect_cbInst`: `f` on `D` and `g⁻¹` elsewhere give a perfect matching.
- `borelPerfect_eq_inter`: `B(G) = B₀(G) ∩ B₁(G)`.
- `isOpen_cbSet`: for clopen instructions `D` is open. If `D` is also closed, the perfect matching
  is clopen (`isLocallyConstant_cbInst`).
-/

noncomputable section
open Classical Filter Topology

namespace Paper3
namespace ColorGraph

/-! ### The set `D` and the perfect matching -/

section Copies

variable {V I : Type*} [TopologicalSpace V] (G : ColorGraph V I) {k : ℕ}

/-- The image of a set of copies under an instruction is a union over the colors and copies. -/
theorem image_step_eq (inst : Inst V I k) (S : Fin k → Set V) (r' : Fin k) :
    {y : V | ∃ x r, x ∈ S r ∧ ∃ i, inst x r = some (i, r') ∧ G.turn i x = y} =
      ⋃ (i : I) (r : Fin k), (G.turn i ⁻¹' (S r ∩ {x | inst x r = some (i, r')})) := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff]
  constructor
  · rintro ⟨x, r, hxS, i, hinst, rfl⟩
    exact ⟨i, r, by simpa [G.invol] using hxS, by simpa [G.invol] using hinst⟩
  · rintro ⟨i, r, hxS, hinst⟩
    exact ⟨G.turn i y, r, hxS, i, hinst, G.invol i y⟩

/-- The part on side `t` of the image of a set of copies under an instruction. -/
def copyImage (t : Bool) (inst : Inst V I k) (S : Fin k → Set V) (r' : Fin k) : Set V :=
  {y | G.side y = t ∧ ∃ x r, x ∈ S r ∧ ∃ i, inst x r = some (i, r') ∧ G.turn i x = y}

/-- The same image as a union over the colors and copies. -/
theorem copyImage_eq (t : Bool) (inst : Inst V I k) (S : Fin k → Set V) (r' : Fin k) :
    G.copyImage t inst S r' = G.sideSet t ∩
      ⋃ (i : I) (r : Fin k), (G.turn i ⁻¹' (S r ∩ {x | inst x r = some (i, r')})) := by
  rw [← G.image_step_eq inst S r']
  rfl

/-- §2.2. The slices of `(gf)^n(X \ g(Y))`. A copy of side 0 lies outside `g(Y)` if `g` leaves it
unused (`cbIterate_zero`). -/
def cbIterate (f g : Inst V I k) : ℕ → Fin k → Set V
  | 0 => fun r => {x | G.side x = false ∧ g x r = none}
  | n + 1 => G.copyImage false g (G.copyImage true f (cbIterate f g n))

/-- §2.2. The slices of `D = ⋃ n, (gf)^n(X \ g(Y))`. -/
def cbSet (f g : Inst V I k) (r : Fin k) : Set V := ⋃ n, G.cbIterate f g n r

/-- §2.2. Use `f` on `D` and `g⁻¹` elsewhere. On side 1 this means `f` on `f(D)` and `g` elsewhere. -/
def cbInst (f g : Inst V I k) : Inst V I k := fun x r =>
  if G.side x = false then
    if x ∈ G.cbSet f g r then f x r else g x r
  else
    if x ∈ G.copyImage true f (G.cbSet f g) r then f x r else g x r

variable {f g : Inst V I k}

/-- §2.2. The first of these sets is `X \ g(Y)`. -/
theorem cbIterate_zero (hg : G.IsMatching k g) (r : Fin k) :
    G.cbIterate f g 0 r = G.sideSet false \ G.copyImage false g (fun _ => G.sideSet true) r := by
  ext x
  constructor
  · rintro ⟨hs, hx⟩
    refine ⟨hs, ?_⟩
    rintro ⟨_, y, s, _, i, hgy, rfl⟩
    rw [(hg y s i r hgy).2] at hx
    cases hx
  · rintro ⟨hs, hx⟩
    refine ⟨hs, ?_⟩
    cases h : g x r with
    | none => rfl
    | some p =>
      obtain ⟨ha, hback⟩ := hg x r p.1 p.2 h
      have hy : G.side (G.turn p.1 x) = true := by
        rw [G.changes p.1 x ha, show G.side x = false from hs]; rfl
      exact (hx ⟨hs, G.turn p.1 x, p.2, hy, p.1, hback, G.invol p.1 x⟩).elim

/-- §2.2. `D = (X \ g(Y)) ⊔ gf(D)`. -/
theorem mem_cbSet_iff (hg : G.IsMatching k g) (x : V) (r : Fin k) :
    x ∈ G.cbSet f g r ↔ G.side x = false ∧ (g x r = none ∨
      ∃ i r', g x r = some (i, r') ∧ G.turn i x ∈ G.copyImage true f (G.cbSet f g) r') := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    cases n with
    | zero => exact ⟨hn.1, Or.inl hn.2⟩
    | succ n =>
      obtain ⟨hs, y, ry, hy, i, hgy, hturn⟩ := hn
      have hback := (hg y ry i r hgy).2
      rw [hturn] at hback
      refine ⟨hs, Or.inr ⟨i, ry, hback, ?_⟩⟩
      have hty : G.turn i x = y := by rw [← hturn, G.invol]
      rw [hty]
      obtain ⟨hy1, x', rx', hx', j, hfx', htx'⟩ := hy
      exact ⟨hy1, x', rx', Set.mem_iUnion.mpr ⟨n, hx'⟩, j, hfx', htx'⟩
  · rintro ⟨hs, hnone | ⟨i, r', hgx, hmem⟩⟩
    · exact Set.mem_iUnion.mpr ⟨0, hs, hnone⟩
    · obtain ⟨hy1, x', rx', hx', j, hfx', htx'⟩ := hmem
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx'
      refine Set.mem_iUnion.mpr ⟨n + 1, hs, G.turn i x, r', ⟨hy1, x', rx', hn, j, hfx', htx'⟩,
        i, (hg x r i r' hgx).2, G.invol i x⟩

/-- **§2.2**: `f` on `D` and `g⁻¹` elsewhere give a perfect matching. -/
theorem isPerfect_cbInst (hf : G.CoversSide false k f) (hg : G.CoversSide true k g) :
    G.IsPerfect k (G.cbInst f g) := by
  have hD_iff := G.mem_cbSet_iff (f := f) hg.1
  let D : Fin k → Set V := G.cbSet f g
  let Df : Fin k → Set V := G.copyImage true f D
  let inst : Inst V I k := fun x r =>
    if G.side x = false then
      if x ∈ D r then f x r else g x r
    else
      if x ∈ Df r then f x r else g x r
  have hmatch : G.IsMatching k inst := by
    intro x r i r' hinst
    by_cases hs : G.side x = false
    · simp only [inst, ite_eq_left hs] at hinst
      by_cases hD : x ∈ D r
      · rw [ite_eq_left hD] at hinst
        have hf' := hf.1 x r i r' hinst
        have hy1 : G.side (G.turn i x) = true := by rw [G.changes i x hf'.1, hs]; rfl
        have hyDf : G.turn i x ∈ Df r' := ⟨hy1, x, r, hD, i, hinst, rfl⟩
        refine ⟨hf'.1, ?_⟩
        simp [inst, hy1, hyDf, hf'.2]
      · rw [ite_eq_right hD] at hinst
        have hg' := hg.1 x r i r' hinst
        have hy1 : G.side (G.turn i x) = true := by rw [G.changes i x hg'.1, hs]; rfl
        have hyNotDf : G.turn i x ∉ Df r' := by
          intro hmem
          exact hD ((hD_iff x r).mpr ⟨hs, Or.inr ⟨i, r', hinst, hmem⟩⟩)
        refine ⟨hg'.1, ?_⟩
        simp [inst, hy1, hyNotDf, hg'.2]
    · have hs1 : G.side x = true := by cases hx : G.side x <;> simp_all
      simp only [inst, ite_eq_right hs] at hinst
      by_cases hDf : x ∈ Df r
      · rw [ite_eq_left hDf] at hinst
        have hf' := hf.1 x r i r' hinst
        have hy0 : G.side (G.turn i x) = false := by rw [G.changes i x hf'.1, hs1]; rfl
        -- Since `x ∈ Df r`, its unique `f`-preimage is `(G.turn i x, r')`, so `G.turn i x ∈ D r'`.
        obtain ⟨_, x0, r0, hx0D, i0, hfx0, htx0⟩ := hDf
        have hfx0' := (hf.1 x0 r0 i0 r hfx0).2
        rw [htx0] at hfx0'
        have heq := hinst.symm.trans hfx0'
        injection heq with hir
        have hi0 : i = i0 := congrArg Prod.fst hir
        have hr0 : r' = r0 := congrArg Prod.snd hir
        have hx0eq : G.turn i x = x0 := by rw [hi0, ← htx0, G.invol]
        have hyD : G.turn i x ∈ D r' := by rw [hx0eq, hr0]; exact hx0D
        refine ⟨hf'.1, ?_⟩
        simp [inst, hy0, hyD, hf'.2]
      · rw [ite_eq_right hDf] at hinst
        have hg' := hg.1 x r i r' hinst
        have hy0 : G.side (G.turn i x) = false := by rw [G.changes i x hg'.1, hs1]; rfl
        have hyNotD : G.turn i x ∉ D r' := by
          intro hyD
          have := (hD_iff (G.turn i x) r').mp hyD
          rcases this.2 with hnone | ⟨j, r'', hgj, hmem⟩
          · rw [hg'.2] at hnone; cases hnone
          · rw [hg'.2] at hgj
            injection hgj with hjr
            have hj : i = j := congrArg Prod.fst hjr
            have hr'' : r = r'' := congrArg Prod.snd hjr
            rw [← hj, ← hr'', G.invol] at hmem
            exact hDf hmem
        refine ⟨hg'.1, ?_⟩
        simp [inst, hy0, hyNotD, hg'.2]
  have hcov : ∀ x r, (inst x r).isSome := by
    intro x r
    by_cases hs : G.side x = false
    · simp only [inst, ite_eq_left hs]
      by_cases hD : x ∈ D r
      · rw [ite_eq_left hD]; exact hf.2 x r hs
      · rw [ite_eq_right hD]
        cases hgx : g x r with
        | none => exact (hD ((hD_iff x r).mpr ⟨hs, Or.inl hgx⟩)).elim
        | some _ => rfl
    · have hs1 : G.side x = true := by cases hx : G.side x <;> simp_all
      simp only [inst, ite_eq_right hs]
      by_cases hDf : x ∈ Df r
      · rw [ite_eq_left hDf]
        obtain ⟨_, x0, r0, _, i0, hfx0, htx0⟩ := hDf
        have hback := (hf.1 x0 r0 i0 r hfx0).2
        rw [htx0] at hback
        simp [hback]
      · rw [ite_eq_right hDf]; exact hg.2 x r hs1
  exact ⟨hmatch, hcov⟩

/-! ### Clopen instructions -/

/-- For a clopen instruction the image of an open set of copies is open. -/
theorem isOpen_copyImage (t : Bool) {inst : Inst V I k} (hc : IsLocallyConstant inst)
    {S : Fin k → Set V} (hS : ∀ r, IsOpen (S r)) (r' : Fin k) :
    IsOpen (G.copyImage t inst S r') := by
  rw [G.copyImage_eq]
  refine (G.isClopen_sideSet t).isOpen.inter (isOpen_iUnion fun i => isOpen_iUnion fun r => ?_)
  exact ((hS r).inter ((hc.comp (fun h => h r)).isOpen_fiber (some (i, r')))).preimage
    (G.turn i).continuous

/-- **§2.2 (clopen instructions)**: the countable union defining `D` is open. -/
theorem isOpen_cbSet (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) (r : Fin k) :
    IsOpen (G.cbSet f g r) := by
  have h : ∀ n r, IsOpen (G.cbIterate f g n r) := by
    intro n
    induction n with
    | zero =>
      intro r
      change IsOpen (G.sideSet false ∩ {x | g x r = none})
      exact (G.isClopen_sideSet false).isOpen.inter ((hg.comp (fun h => h r)).isOpen_fiber none)
    | succ n ih => exact G.isOpen_copyImage false hg (G.isOpen_copyImage true hf ih)
  exact isOpen_iUnion fun n => h n r

/-- §2.2. If the set `D` of two clopen instructions is also closed, the perfect matching is clopen. -/
theorem isLocallyConstant_cbInst [Finite I] (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (hD : ∀ r, IsClosed (G.cbSet f g r)) : IsLocallyConstant (G.cbInst f g) := by
  have hD' : ∀ r, IsClopen (G.cbSet f g r) := fun r => ⟨hD r, G.isOpen_cbSet hf hg r⟩
  have hDf : ∀ r', IsClopen (G.copyImage true f (G.cbSet f g) r') := fun r' => by
    rw [G.copyImage_eq]
    refine (G.isClopen_sideSet true).inter
      (isClopen_iUnion_of_finite fun i => isClopen_iUnion_of_finite fun r => ?_)
    exact ((hD' r).inter ((hf.comp (fun h => h r)).isClopen_fiber (some (i, r')))).preimage
      (G.turn i).continuous
  refine locallyConstant_pi fun r => ?_
  have h := locallyConstant_if (G.isClopen_sideSet false)
    (locallyConstant_if (hD' r) (hf.comp fun h => h r) (hg.comp fun h => h r))
    (locallyConstant_if (hDf r) (hf.comp fun h => h r) (hg.comp fun h => h r))
  refine (congrArg IsLocallyConstant (funext fun x => ?_)).mpr h
  by_cases hs : G.side x = false <;> simp [cbInst, sideSet, hs]

end Copies

/-! ### Borel instructions: why one list is redundant (`B = B₀ ∩ B₁`) -/

variable {V I : Type*} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
  [Fintype I] (G : ColorGraph V I)

/-- The image of a Borel set of copies under a Borel instruction is Borel. -/
theorem measurableSet_image_step {k : ℕ} {inst : Inst V I k} (_hm : G.IsMatching k inst)
    (hb : IsBorelMap inst) {S : Fin k → Set V} (hS : ∀ r, MeasurableSet (S r)) (r' : Fin k) :
    MeasurableSet {y : V | ∃ x r, x ∈ S r ∧ ∃ i, inst x r = some (i, r') ∧ G.turn i x = y} := by
  rw [G.image_step_eq inst S r']
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun r => ?_
  have hfib : MeasurableSet {x | inst x r = some (i, r')} := by
    have hcomp := hb.comp_of_lc (fun f => f r) (some (i, r'))
    simpa [Set.preimage] using hcomp
  exact (G.turn i).continuous.measurable ((hS r).inter hfib)

/-- **§2.2 (Borel Cantor–Bernstein)**: `B(G) = B₀(G) ∩ B₁(G)`. -/
theorem borelPerfect_eq_inter : G.borelPerfect = G.borelSide false ∩ G.borelSide true := by
  ext k
  constructor
  · intro hk
    exact ⟨G.borelPerfect_subset_borelSide false hk, G.borelPerfect_subset_borelSide true hk⟩
  · rintro ⟨⟨f, hf, hbf⟩, ⟨g, hg, hbg⟩⟩
    refine ⟨G.cbInst f g, G.isPerfect_cbInst hf hg, ?_⟩
    have hS0 : MeasurableSet (G.sideSet false) := (G.isClopen_sideSet false).isOpen.measurableSet
    have hS1 : MeasurableSet (G.sideSet true) := (G.isClopen_sideSet true).isOpen.measurableSet
    have hit_meas : ∀ n r, MeasurableSet (G.cbIterate f g n r) := by
      intro n
      induction n with
      | zero =>
        intro r
        have hnone : MeasurableSet {x | g x r = none} := by
          simpa [Set.preimage] using hbg.comp_of_lc (fun h => h r) none
        exact hS0.inter hnone
      | succ n ih =>
        intro r
        exact hS0.inter (G.measurableSet_image_step hg.1 hbg
          (fun r' => hS1.inter (G.measurableSet_image_step hf.1 hbf ih r')) r)
    have hD_meas : ∀ r, MeasurableSet (G.cbSet f g r) := fun r =>
      MeasurableSet.iUnion (fun n => hit_meas n r)
    have hDf_meas : ∀ r', MeasurableSet (G.copyImage true f (G.cbSet f g) r') := fun r' =>
      hS1.inter (G.measurableSet_image_step hf.1 hbf hD_meas r')
    apply isBorelMap_pi
    intro r a
    have hfa : MeasurableSet {x | f x r = a} := by
      simpa [Set.preimage] using hbf.comp_of_lc (fun h => h r) a
    have hga : MeasurableSet {x | g x r = a} := by
      simpa [Set.preimage] using hbg.comp_of_lc (fun h => h r) a
    have hpre : (fun x => G.cbInst f g x r) ⁻¹' {a} =
        (G.sideSet false ∩ ((G.cbSet f g r ∩ {x | f x r = a}) ∪
          ((G.cbSet f g r)ᶜ ∩ {x | g x r = a}))) ∪
        ((G.sideSet false)ᶜ ∩ ((G.copyImage true f (G.cbSet f g) r ∩ {x | f x r = a}) ∪
          ((G.copyImage true f (G.cbSet f g) r)ᶜ ∩ {x | g x r = a}))) := by
      ext x
      by_cases hs : G.side x = false <;> by_cases hD : x ∈ G.cbSet f g r <;>
        by_cases hDf : x ∈ G.copyImage true f (G.cbSet f g) r <;>
        simp [cbInst, sideSet, hs, hD, hDf]
    rw [hpre]
    exact (hS0.inter (((hD_meas r).inter hfa).union ((hD_meas r).compl.inter hga))).union
      (hS0.compl.inter (((hDf_meas r).inter hfa).union ((hDf_meas r).compl.inter hga)))

end ColorGraph
end Paper3
