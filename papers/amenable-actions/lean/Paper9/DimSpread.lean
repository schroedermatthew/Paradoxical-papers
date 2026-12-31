import Paper9.DimStages

/-! The B-neighborhood of each color becomes one tile. Keep a single
clopen choice of a witnessing mark at each covered point. -/
open Set TopologicalSpace Filter
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Dim
variable {H X : Type} [Group H] [TopologicalSpace X] [MulAction H X]
    {N M : Subgroup H} {B E D : Finset H} {k : ℕ}

variable [N.Normal] [ContinuousConstSMul H X]

lemma spread (le : N ≤ M) (bm : ∀ b ∈ B, b ∈ M) (s : Sym B)
    (p : Marks N k X) (h : p.safe B (B⁻¹ * D * B)) (i : Fin (k+1)) :
    ∃ v : Tile M X, v.ok D ∧ ∀ x, (∃ b ∈ B, p.c (b • x) = some i) → x ∈ v.U := by
  let V (x : X) (g : H) := p.c (g • x) = some i
  have l (g : H) : IsLocallyConstant fun x => V x g :=
    (p.lc.comp_continuous (continuous_const_smul g)).comp (· = some i)
  let U (x : X) := ∃ b ∈ B, V x b
  have u : IsLocallyConstant U := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [B.eventually_all.mpr (fun g _ => (l g).eventually_eq x)] with y e
    exact propext (exists_congr fun g => and_congr_right fun m => iff_of_eq (e g m))
  obtain ⟨f,c,a⟩ := choose_move B V l
  let g (x : X) := @ite H (U x) (Classical.propDecidable _) (f x) 1
  have cg : IsLocallyConstant g := u.comp₂ c fun b v => if b then v else 1
  have j (x) (hx : U x) : g x ∈ B ∧ p.c (g x • x) = some i := by
    rw [show g x = f x from ite_eq_left hx]
    exact a x hx
  have fg : (range g).Finite := (B.finite_toSet.insert 1).subset (by
    rintro _ ⟨x,rfl⟩
    by_cases e : U x
    · exact Or.inr (j x e).1
    exact Or.inl (ite_eq_right e))
  have mem (x : X) : g x ∈ M := by
    by_cases z : U x
    · exact bm _ (j x z).1
    rw [show g x = 1 from ite_eq_right z]
    exact M.one_mem
  refine ⟨⟨{x | U x},Cut.closed_test u,fun x => p.a (g x • x)*g x,
    (p.la.comp_continuous (Cut.move cg)).comp₂ cg (· * ·),
    (p.fin.image2 (· * ·) fg).subset (by
      rintro _ ⟨x,rfl⟩; exact ⟨_,mem_range_self _,_,mem_range_self x,rfl⟩),
    fun x => M.mul_mem (le (p.mem _)) (mem _)⟩,?_,fun _ e => e⟩
  intro d m x hx hy
  have r := j _ hx
  have t := j _ hy
  have a : g (d • x)*d*(g x)⁻¹ ∈ B⁻¹ * D * B := Finset.mem_mul.mpr
    ⟨_,Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨_,s _ t.1,inv_inv _⟩,_,m,rfl⟩,_,s _ r.1,rfl⟩
  have e := h _ a (g x • x) (by simp [r.2])
  rw [mul_smul,inv_smul_smul,mul_smul] at e
  have eq := (e (by simp [t.2]) (Or.inl (r.2.trans t.2.symm))).2
  change p.a (g (d • x) • (d • x)) * g (d • x) * d = p.a (g x • x)*g x
  rw [← eq]
  group

end Paper9.Dim
