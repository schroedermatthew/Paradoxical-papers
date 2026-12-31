import Paper6.BoardInput

/-! # Applying (18) before and after the marking limit (§§6.3, 7.1, 7.5)

For finite patterns apply the rule on one orbit. At the limit run it
on the marked image with its Borel structure. -/

noncomputable section
namespace Paper6.Board
open Classical Function Set Topology TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes
open EdgeValues

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F} {J : ℕ → Shape Γ} {w : ℕ → P.space}
  {S : Finset Γ} {D : Proper S} {E : ℕ → Set B} {X : SubMulAction Γ P.space}
  {H : MarkSetup D P.readings} {t : ℕ → Test Γ B}

/-- Common conclusion of the two row calculations in §7.1. -/
def Filler (H : MarkSetup D P.readings) : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [MulAction Γ Z] [ContinuousConstSMul Γ Z] {J E w t},
    Paper1.IsFreeAction Γ Z → ∀ (u : Input H J E w t Z) k, u.Solutions k

def moved (N : ℕ → Set Γ) (g : Γ) (i : ℕ) : Set Γ := {v | g⁻¹*v ∈ N i}

theorem valid_move {b : B} {N : ℕ → Set Γ} (d : Valid H J E w t b N) (g : Γ) :
    Valid H J E w t (g • b) (moved N g) := by
  have ne (i) (hi : (moved N g i).Nonempty) : (N i).Nonempty :=
    hi.elim fun v hv => ⟨g⁻¹*v,hv⟩
  refine ⟨fun i v hv => (sites_shift g b i v).mpr (d.adm i hv),
    fun i hi => d.hist i (ne i hi),?_⟩
  intro i hi j l jl hl v hv u hu diff out x hx y hy
  have mv {a z : Γ} {k : ℕ} (hz : z ∈ hole J a k) : g⁻¹*z ∈ hole J (g⁻¹*a) k := by
    obtain ⟨p,hp,rfl⟩ := (mem_hole _ _ _ _).mp hz
    exact (mem_hole _ _ _ _).mpr ⟨_,hp,mul_assoc _ _ _⟩
  rw [← D.left g⁻¹]
  apply d.sep i (ne i hi) _ _ jl hl (g⁻¹*v) hv (g⁻¹*u) hu _ _ _ (mv hx) _ (mv hy)
  · exact fun e => diff (Prod.ext (mul_left_cancel (Prod.mk.inj e).1) (Prod.mk.inj e).2)
  · simpa [mul_assoc] using out

theorem Filler.one (fill : Filler H) {b : B} {N : ℕ → Set Γ}
    (d : Valid H J E w t b N) (k : ℕ) :
    ∃ f, Fills P J b N k (EdgeValues.initial J w N k) f := by
  let _ : TopologicalSpace Γ := ⊥
  let _ : DiscreteTopology Γ := ⟨rfl⟩
  let _ : MeasurableSpace Γ := borel Γ
  let _ : BorelSpace Γ := ⟨rfl⟩
  let _ : ContinuousConstSMul Γ Γ := ⟨fun _ => continuous_of_discreteTopology⟩
  let u : Input H J E w t Γ :=
    { base := ⟨fun g => g • b,continuous_of_discreteTopology⟩
      eqv := fun g x => mul_smul g x b
      mark := moved N
      cl := fun _ _ => isClopen_discrete _
      shift := fun g x i v => by simp [moved,smul_eq_mul,mul_assoc]
      valid := valid_move d }
  obtain ⟨a,ha,_⟩ := (fill (fun g x e => mul_right_cancel (e.trans (one_mul x).symm)) u k).1
  have hm : u.mark 1 = N := by ext; simp [u,moved]
  have hb : u.base 1 = b := one_smul _ _
  have h := ha 1
  unfold Input.Solves Input.pre at h
  rw [hm,hb] at h
  exact ⟨_,h⟩

theorem Filler.finite (fill : Filler H) (tr : Transport H) : H.Completes := by
  refine completes tr ?_
  intro J E w t n hist b N adm _ sep _ empty k f part
  have d := valid_finite hist adm sep empty
  obtain ⟨a,ha⟩ := fill.one d k
  refine ⟨a,ha.1,fun x s e => (ha.2 _ _ e).trans ?_⟩
  have aux (i) (hi : k ≤ i) (g) (hg : g ∈ N i)
      (e : x ∈ hole J g i ∨ P.endAt b k x s ∈ hole J g i) :=
    ((d.partial_row tr k).hit _ hi g hg x s e).trans (part.hit _ hi g hg x s e).symm
  rcases e with e|e
  · obtain ⟨_,i,hi,_,g,hg,hx⟩ := mem_iUnion.mp e
    exact aux i hi g hg (.inl hx)
  obtain ⟨_,i,hi,_,g,hg,hx⟩ := mem_iUnion.mp e
  exact aux i hi g hg (.inr hx)

def limitInput (h : Limit D J E w X) (hist : ∀ n, H.History J E w t n) :
    Input H J E w t (marked X) where
  base := baseMap X
  eqv _ _ := rfl
  mark := M X
  cl := M_clopen X
  shift := M_shift X
  valid := h.valid hist

variable [ContinuousConstSMul Γ B] [MeasurableSpace (marked X)] [BorelSpace (marked X)]

theorem Filler.limit (fill : Filler H) (tr : Transport H)
    (h : Limit D J E w X) (hist : ∀ n, H.History J E w t n)
    (free : Paper1.IsFreeAction Γ B) :
    Nonempty (Canonical J w X) ∧ ∀ r : marked X, ∀ k, 1 ∉ covered J r.val k →
      ∃ a b, fits P J w r.val k a ∧ fits P J w r.val k b ∧ a ≠ b := by
  have ok := fill (Z := ↥(marked X))
    (fun g r e => free g r.val.1 (congrArg (fun a : marked X => a.val.1) e))
    (limitInput h hist)
  choose a ha ma ea using fun k => (ok k).1
  refine ⟨⟨a,fun k r => h.fits_of_fill hist tr r k (ha k r),ma,ea⟩,?_⟩
  intro r k hr
  obtain ⟨f,g,hf,hg,ne⟩ := (ok k).2 r hr
  exact ⟨f,g,h.fits_of_fill hist tr r k hf,h.fits_of_fill hist tr r k hg,ne⟩

end Paper6.Board
