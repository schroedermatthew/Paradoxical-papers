import Paper9.CutAtlas

/-! An edge in the finite table is equality of translated arrows,
not an equality test on units. This also handles isotropy. -/
open Set TopologicalSpace Paper8.Fiber.Selection
open scoped Classical
noncomputable section
namespace Paper9.Cut.Atlas
variable {G X D I L : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [TopologicalSpace I] [DiscreteTopology I] [Fintype I] [ContinuousConstSMul G X]
    (E : Atlas G X D) (p : Triple G X I L) (T : Finset G)

def board (z : X) : Table (I × T) := fun a i b j =>
  let u := p.data (Triple.source T z a) i
  let v := p.data (Triple.source T z b) j
  u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2 ∧ E.arrow z (u.1*a.2.val) = E.arrow z (v.1*b.2.val)

lemma board_lc : IsLocallyConstant (E.board p T) := by
  have h (a : I × T) : Continuous fun z : X => Triple.source T z a :=
    continuous_const.prodMk (continuous_const_smul _)
  refine vector _ fun a => vector _ fun i => vector _ fun b => vector _ fun j => ?_
  let u (z : X) := p.data (Triple.source T z a) i
  let v (z : X) := p.data (Triple.source T z b) j
  have hu : IsLocallyConstant u := (p.fixed i).comp_continuous (h a)
  have hv : IsLocallyConstant v := (p.fixed j).comp_continuous (h b)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [hu.eventually_eq x,hv.eventually_eq x,
    (E.localEq ((u x).1*a.2.val) ((v x).1*b.2.val)).eventually_eq x] with y hy ky ey
  unfold board
  dsimp only
  dsimp only [u,v] at hy ky ey
  rw [hy,ky,ey]

def charge (x : I × X) (s : T) :=
  Table.pay (E.board p T (s.val⁻¹ • x.2)) (x.1,s)

lemma charge_lc : IsLocallyConstant (E.charge p T) := by
  refine vector _ fun s => ?_
  have l : IsLocallyConstant (Prod.fst : I × X → I) :=
    (IsLocallyConstant.iff_continuous _).mpr continuous_fst
  exact l.comp₂ ((E.board_lc p T).comp_continuous
    ((continuous_const_smul s.val⁻¹).comp continuous_snd)) (fun a t => Table.pay t (a,s))

variable [CompactSpace X]

theorem pay (M : p.graph.State) (hc : M.clean (Fintype.card (I × T) + 1))
    {x y : I × X} {i j} (hx : M.idle x) (e : p.rival x i y j)
    (s t : T) (he : E.arrow (s.val⁻¹ • x.2) (p.delta x i y j * s.val) =
      E.arrow (s.val⁻¹ • x.2) t.val) :
    E.charge p T x s = i ∨ E.charge p T y t = j := by
  let z := s.val⁻¹ • x.2
  let a := (x.1,s)
  let b := (y.1,t)
  have f : Triple.source T z a = x := Prod.ext rfl (smul_inv_smul _ _)
  have g : t.val • z = y.2 := by
    rw [← E.endpoint he,mul_smul,smul_inv_smul,p.send e]
  have k : Triple.source T z b = y := Prod.ext rfl g
  let R := E.board p T z
  have symm {v i w j} (h : R v i w j) : R w j v i :=
    ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
  have proj {v i w j} (h : R v i w j) :
      p.graph.edge (Triple.source T z v) i (Triple.source T z w) j := by
    have l := E.endpoint h.2.2
    rw [mul_smul,mul_smul] at l
    exact ⟨h.1,h.2.1,l⟩
  have link : R a i b j := by
    unfold R board
    dsimp only
    rw [f,k]
    refine ⟨e.1,e.2.1,?_⟩
    have eq := (E.cancel (p.data y j).1).mpr he
    rw [Triple.delta,← mul_assoc,mul_inv_cancel_left] at eq
    exact eq
  have u := Table.charged (Triple.source T z) symm proj M hc (f.symm ▸ hx) link
  rcases u with h|h
  · exact Or.inl h
  right
  unfold charge
  rw [← g,inv_smul_smul]
  exact h

end Paper9.Cut.Atlas
