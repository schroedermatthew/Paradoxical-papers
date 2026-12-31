import Paper9.AbsorbStable

/-! §6.1. The kernel of a continuous map moving inside a single
tower is a tower. A local agreement of labels suffices because
a chart can be restricted and extended by a clopen transposition. -/

open Set Filter Topology
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    {R : X → X → Prop}

lemma local_move (e : Equivalence R) {x : X} (h : X ≃ₜ X)
    (ev : ∀ᶠ z in 𝓝 x, R z (h z)) :
    ∃ g : X ≃ₜ X, g x = h x ∧ ∀ z, R z (g z) := by
  classical
  by_cases eq : x = h x
  · exact ⟨Homeomorph.refl _,eq,e.refl⟩
  obtain ⟨P,Q,op,oq,hp,hq,d⟩ := t2_separation eq
  obtain ⟨U,⟨cu,ux⟩,sub⟩ := (nhds_basis_isClopen x).mem_iff.mp
    (inter_mem ev (inter_mem (op.mem_nhds hp) (h.continuous.continuousAt (oq.mem_nhds hq))))
  let V := h '' U
  have cv : IsClopen V := ⟨h.isClosedMap U cu.1,h.isOpenMap U cu.2⟩
  have dis : Disjoint U V := by
    apply Set.disjoint_left.mpr
    rintro _ hy ⟨z,hz,rfl⟩
    exact Set.disjoint_left.mp d (sub hy).2.1 (sub hz).2.2
  let a (z : X) := if z ∈ U then h z else if z ∈ V then h.symm z else z
  have left (z) (hz : z ∈ U) : a z = h z := ite_eq_left hz
  have right (z) (hz : z ∈ V) : a z = h.symm z := by
    simp [a,hz,show z ∉ U from fun hu => Set.disjoint_left.mp dis hu hz]
  have inv : Function.Involutive a := by
    intro z
    by_cases u : z ∈ U
    · rw [left z u,right _ (mem_image_of_mem _ u),h.symm_apply_apply]
    by_cases v : z ∈ V
    · obtain ⟨y,hy,rfl⟩ := v
      rw [right _ (mem_image_of_mem _ hy),h.symm_apply_apply,left y hy]
    · simp [a,u,v]
  have cont : Continuous a := by
    unfold a
    refine continuous_if ?_ h.continuous.continuousOn
      (continuous_if ?_ h.symm.continuous.continuousOn continuous_id.continuousOn).continuousOn
    · simp [cu.frontier_eq]
    · simp [cv.frontier_eq]
  refine ⟨⟨⟨a,a,inv,inv⟩,cont,cont⟩,left x ux,?_⟩
  intro z
  change R z (a z)
  by_cases u : z ∈ U
  · rw [left _ u]
    exact (sub u).1
  by_cases v : z ∈ V
  · rw [right _ v]
    obtain ⟨y,hy,rfl⟩ := v
    rw [h.symm_apply_apply]
    exact e.symm (sub hy).1
  · simpa only [a,ite_eq_right u,ite_eq_right v] using e.refl z

lemma kernel_tower (t : AFTower R) {f : X → X} (cf : Continuous f)
    (m : ∀ z, R z (f z)) : AFTower (fun x y => f x = f y) := by
  have eqv : Equivalence (fun x y => f x = f y) := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  have sub {x y} (e : f x = f y) : R x y := by
    have r := m x
    rw [e] at r
    exact t.equiv.trans r (t.equiv.symm (m y))
  refine ⟨eqv,isClosed_eq (cf.comp continuous_fst) (cf.comp continuous_snd),?_,?_⟩
  · intro x y h
    obtain ⟨g,rfl,mv⟩ := t.moves _ _ (sub h)
    exact local_move eqv g (stable_eq t cf (cf.comp g.continuous)
      (fun z => t.equiv.trans (t.equiv.symm (m z)) (t.equiv.trans (mv z) (m _))) h)
  · intro x
    obtain ⟨V,o,v,s⟩ := t.separated x
    exact ⟨V,o,v,fun _ a _ b h => s _ a _ b (sub h)⟩

end Paper9.Absorb
