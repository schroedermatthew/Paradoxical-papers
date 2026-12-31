import Paper9.CoverDeck

/-! Only arrows from one prescribed source sheet are used in
the Reiter sums. Their actual labels determine the source point. -/
open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut.Etale
variable {X D I : Type} [TopologicalSpace X] [TopologicalSpace D] (E : Etale X D)

def valid (i : I) (y : Units X I) (g : E.Deck I) : Prop :=
  (g⁻¹ • y).1.2 = false ∧ (g⁻¹ • y).2 = i

theorem valid_eq (i : I) (y : Units X I) (g : E.Deck I) (h : E.valid i y g) :
    g⁻¹ • y = ((E.src (E.incoming y g),false),i) := by
  rw [incoming,E.source]
  exact Prod.ext (Prod.ext rfl h.1) h.2

variable [TopologicalSpace I] [DiscreteTopology I] [T2Space D]

def charts (i : I) (T : Finset (E.Deck I)) : ChartList (Units X I) D T where
  d y s := E.incoming y s.val
  ok y s := E.valid i y s.val
  cont t := E.continuous_incoming t.val
  eq s t := E.incoming_eq _ _
  loc s := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    let f (x : Units X I) := ((s.val⁻¹ • x).1.2,(s.val⁻¹ • x).2)
    have c : Continuous f := ((continuous_snd.comp continuous_fst).prodMk continuous_snd).comp
      (continuous_const_smul s.val⁻¹)
    have u : ∀ᶠ x in 𝓝 y, f x = f y :=
      c.continuousAt ((isOpen_discrete {f y}).mem_nhds (mem_singleton _))
    filter_upwards [u] with x hx
    obtain ⟨a,b⟩ := Prod.mk.inj hx
    simp only [valid,a,b]

theorem link (i : I) (y : Units X I) (g s t : E.Deck I)
    (a : E.valid i y s) (b : E.valid i (g • y) t)
    (eq : E.incoming (g • y) t = E.mul (E.label y.1 g.1) (E.incoming y s)) :
    (E.book I).arrow (s⁻¹ • y) (g*s) = (E.book I).arrow (s⁻¹ • y) t := by
  have src : E.src (E.label y.1 g.1) = E.dst (E.incoming y s) := by
    rw [E.source,E.dst_incoming]
  have same : t⁻¹ • (g • y) = s⁻¹ • y := by
    rw [E.valid_eq i _ _ b,E.valid_eq i _ _ a,eq,E.src_mul src]
  have left : (g*s) • (s⁻¹ • y) = g • y := by rw [mul_smul,smul_inv_smul]
  have right : t • (s⁻¹ • y) = g • y := by rw [← same,smul_inv_smul]
  have lab : E.label (s⁻¹ • y).1 (g*s).1 = E.label (s⁻¹ • y).1 t.1 := by
    change E.label (s.1⁻¹ • y.1) (g.1*s.1) = _
    rw [E.label_mul,smul_inv_smul]
    change E.mul _ (E.incoming y s) = _
    rw [← eq,← same]
    rfl
  exact Prod.ext (Prod.ext lab (congrArg (fun z : Units X I => z.1.2)
    (left.trans right.symm))) (congrArg (fun z : Units X I => z.2) (left.trans right.symm))

end Paper9.Cut.Etale
