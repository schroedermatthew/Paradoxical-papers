import Paper9.EtalePatch

/-! A patch directed between distinct sheets extends by its
inverse on the target and the unit arrows on the complement. -/

open Set Topology Filter TopologicalSpace
noncomputable section
namespace Paper9.Cut

namespace Etale.Patch
variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D] {E : Etale X D}
    (p : E.Patch)

theorem swap (a b : Bool) (ne : a ≠ b) :
    ∃ g : E.Full, ∀ d ∈ p.K, E.label (E.src d,a) g = d ∧ g • (E.src d,a) = (E.dst d,b) := by
  classical
  let A := {x : X × Bool | x.1 ∈ E.src '' p.K ∧ x.2 = a}
  let B := {x : X × Bool | x.1 ∈ E.dst '' p.K ∧ x.2 = b}
  have ca : IsClopen A := (p.left.preimage continuous_fst).inter
    ((isClopen_discrete {a}).preimage continuous_snd)
  have cb : IsClopen B := (p.right.preimage continuous_fst).inter
    ((isClopen_discrete {b}).preimage continuous_snd)
  let instr (x : X × Bool) := if x ∈ A then (p.src_chart.symm x.1,b)
    else if x ∈ B then (E.inv (p.dst_chart.symm x.1),a) else (E.unit x.1,x.2)
  have left {x} (h : x ∈ A) : instr x = (p.src_chart.symm x.1,b) := ite_eq_left h
  have right {x} (h : x ∈ B) : instr x = (E.inv (p.dst_chart.symm x.1),a) := by
    have k : x ∉ A := fun m => ne (m.2.symm.trans h.2)
    unfold instr
    rw [ite_eq_right k,ite_eq_left h]
  have out {x} (h : x ∉ A ∪ B) : instr x = (E.unit x.1,x.2) := by
    unfold instr
    rw [ite_eq_right (show x ∉ A from fun m => h (.inl m)),
      ite_eq_right (show x ∉ B from fun m => h (.inr m))]
  have c : Continuous instr := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x ∈ A ∪ B
    · rcases h with h|h
      · have hx : x.1 ∈ p.src_chart.target := by
          obtain ⟨d,m,e⟩ := h.1
          rw [← e,p.src_eq]
          exact p.src_chart.map_source (p.src_le m)
        have l : ContinuousAt (fun y : X × Bool => (p.src_chart.symm y.1,b)) x :=
          ((p.src_chart.continuousAt_symm hx).comp continuousAt_fst).prodMk continuousAt_const
        exact l.congr_of_eventuallyEq ((ca.2.eventually_mem h).mono fun _ hz => left hz)
      · have hx : x.1 ∈ p.dst_chart.target := by
          obtain ⟨d,m,e⟩ := h.1
          rw [← e,p.dst_eq]
          exact p.dst_chart.map_source (p.dst_le m)
        have l : ContinuousAt (fun y : X × Bool => (E.inv (p.dst_chart.symm y.1),a)) x :=
          (E.inv_continuous.continuousAt.comp
            ((p.dst_chart.continuousAt_symm hx).comp continuousAt_fst)).prodMk continuousAt_const
        exact l.congr_of_eventuallyEq ((cb.2.eventually_mem h).mono fun _ hz => right hz)
    have l : Continuous (fun y : X × Bool => (E.unit y.1,y.2)) :=
      (E.unit_continuous.comp continuous_fst).prodMk continuous_snd
    apply l.continuousAt.congr_of_eventuallyEq
    filter_upwards [(ca.1.union cb.1).isOpen_compl.mem_nhds h] with z hz using out hz

  have fwd (d : D) (m : d ∈ p.K) : instr (E.src d,a) = (d,b) := by
    rw [left (show (E.src d,a) ∈ A from ⟨mem_image_of_mem _ m,rfl⟩)]
    exact Prod.ext (p.src_back m) rfl
  have rev (d : D) (m : d ∈ p.K) : instr (E.dst d,b) = (E.inv d,a) := by
    rw [right (show (E.dst d,b) ∈ B from ⟨mem_image_of_mem _ m,rfl⟩)]
    exact Prod.ext (congrArg E.inv (p.dst_back m)) rfl
  let t (x : X × Bool) := (E.dst (instr x).1,(instr x).2)
  have fwdT (d) (m : d ∈ p.K) : t (E.src d,a) = (E.dst d,b) := by unfold t; rw [fwd d m]
  have revT (d) (m : d ∈ p.K) : t (E.dst d,b) = (E.src d,a) := by
    simp only [t,rev d m,E.dst_inv]
  have fix (x) (h : x ∉ A ∪ B) : t x = x := by simp only [t,out h,E.dst_unit]
  have ct : Continuous t := (E.dst_continuous.comp c.fst).prodMk c.snd
  have laws (x) : t (t x) = x ∧ E.src (instr x).1 = x.1 := by
    by_cases h : x ∈ A ∪ B
    · obtain ⟨x,j⟩ := x
      change (x ∈ E.src '' p.K ∧ j = a) ∨ (x ∈ E.dst '' p.K ∧ j = b) at h
      rcases h with ⟨⟨d,m,rfl⟩,rfl⟩|⟨⟨d,m,rfl⟩,rfl⟩
      · rw [fwdT d m,revT d m,fwd d m]
        exact ⟨rfl,rfl⟩
      · rw [revT d m,fwdT d m,rev d m]
        exact ⟨rfl,E.src_inv d⟩
    rw [fix x h,fix x h,out h]
    exact ⟨rfl,E.src_unit _⟩
  have i : Function.Involutive t := fun x => (laws x).1
  let T : (X × Bool) ≃ₜ (X × Bool) := ⟨⟨t,t,i,i⟩,ct,ct⟩
  let g : E.Full := ⟨T,fun x => (instr x).1,c.fst,fun x => (laws x).2,fun _ => rfl⟩
  exact ⟨g,fun d m => ⟨congrArg Prod.fst (fwd d m),fwdT d m⟩⟩

end Etale.Patch
end Paper9.Cut
