import Paper9.EtaleFull

/-! §3.2. The full-bisection atlas remembers the target sheet
and the arrow. Equality propagates locally in the source chart. -/

open Set Topology Filter TopologicalSpace
noncomputable section
namespace Paper9.Cut

namespace Etale
variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D] (E : Etale X D)

def arrow (x : X × Bool) (g : E.Full) : D × Bool := (E.label x g,(g • x).2)

theorem arrow_continuous (g : E.Full) : Continuous (fun x => E.arrow x g) :=
  (E.label_continuous g).prodMk (continuous_snd.comp (continuous_const_smul g))

theorem endpoint {x : X × Bool} {g h : E.Full} (e : E.arrow x g = E.arrow x h) :
    g • x = h • x := by
  obtain ⟨d,t⟩ := Prod.mk.inj e
  exact Prod.ext ((E.target x g).symm.trans ((congrArg E.dst d).trans (E.target x h))) t

theorem arrow_mul {x : X × Bool} {g h : E.Full} (k : E.Full)
    (e : E.arrow x g = E.arrow x h) : E.arrow x (k*g) = E.arrow x (k*h) := by
  have d : E.label x g = E.label x h := congrArg Prod.fst e
  unfold arrow
  rw [E.label_mul,E.label_mul,d,mul_smul,mul_smul,E.endpoint e]

theorem local_label {Y : Type} [TopologicalSpace Y] {f g : Y → D} {x : Y}
    (cf : ContinuousAt f x) (cg : ContinuousAt g x) (same : ∀ᶠ y in 𝓝 x, E.src (f y) = E.src (g y))
    (eq : f x = g x) : f =ᶠ[𝓝 x] g := by
  obtain ⟨e,m,u⟩ := E.src_local (f x)
  have n : g x ∈ e.source := eq ▸ m
  filter_upwards [cf (e.open_source.mem_nhds m),cg (e.open_source.mem_nhds n),same]
    with y a b c
  exact e.injOn a b (by rwa [← u])

theorem local_arrow [T2Space D] (g h : E.Full) :
    IsLocallyConstant (fun x => E.arrow x g = E.arrow x h) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases e : E.arrow x g = E.arrow x h
  · obtain ⟨d,t⟩ := Prod.mk.inj e
    have l := E.local_label (E.label_continuous g).continuousAt
      (E.label_continuous h).continuousAt
      (Eventually.of_forall fun y => by rw [E.source,E.source]) d
    have c := (continuous_snd.comp (continuous_const_smul g)).continuousAt
      (x := x) ((isOpen_discrete {(g • x).2}).mem_nhds (mem_singleton _))
    have b := (continuous_snd.comp (continuous_const_smul h)).continuousAt
      (x := x) ((isOpen_discrete {(h • x).2}).mem_nhds (mem_singleton _))
    filter_upwards [l,c,b] with y a u v
    exact propext (iff_of_true (Prod.ext a (Eq.trans u (t.trans (Eq.symm v)))) e)
  have ne := (isClosed_eq (E.arrow_continuous g) (E.arrow_continuous h)).isOpen_compl
  filter_upwards [ne.mem_nhds e] with y h'
  exact propext (iff_of_false h' e)

def atlas [T2Space D] : Atlas E.Full (X × Bool) (D × Bool) where
  arrow := E.arrow
  localEq := E.local_arrow
  endpoint := E.endpoint
  cancel k := ⟨fun u => by simpa using E.arrow_mul k⁻¹ u,E.arrow_mul k⟩

end Etale
end Paper9.Cut
