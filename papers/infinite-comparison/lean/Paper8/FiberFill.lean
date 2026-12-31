import Paper8.FiberImprove

/-! §8.4. Start with a tentative port at every vertex. On conflicts
give priority to the true bit. The improvement procedure can only
leave vertices which were originally in a conflict unmatched. -/

namespace Paper8.Fiber.Selection
variable {V : Type} [TopologicalSpace V] (G : Graph V)

theorem Graph.fill (d : ℕ) (a : V → Port) (ha : IsLocallyConstant a)
    (save : ∀ M : G.State, M.clean d → ∀ x, M.idle x → ∀ y, ¬ G.edge x (a x) y (a y)) :
    ∃ f : V → Port, IsLocallyConstant f ∧ ∀ x y, ¬ G.edge x (f x) y (f y) := by
  classical
  let hit (x : V) (i : Port) := ∃ y j, G.edge x i y j ∧ a y = j
  have hhit : IsLocallyConstant hit := vector_lc _ fun i =>
    G.across i (fun y j => a y = j) (fun j => ha.comp (· = j))
  let keep (x : V) := G.bit x (a x) = true ∨ ¬ hit x (a x)
  have hk : IsLocallyConstant keep :=
    (ha.comp₂ (vector_lc _ G.bit_lc) (fun i b => b i)).comp₂
      (ha.comp₂ hhit (fun i h => h i)) (fun b c => b = true ∨ ¬ c)
  let M : G.State :=
    { uses := fun x i => a x = i ∧ keep x
      localTest := fun i => ha.comp₂ hk (fun j b => j = i ∧ b)
      single := fun h k => h.1.symm.trans k.1
      valid := by
        rintro x i y j e ⟨rfl,h⟩ ⟨rfl,k⟩
        exact G.opposite e ((h.resolve_right (fun u => u ⟨_,_,e,rfl⟩)).trans
          (k.resolve_right (fun u => u ⟨_,_,G.flip e,rfl⟩)).symm) }
  obtain ⟨N,hn,old⟩ := M.improve d
  have all (x : V) : ∃ i, N.uses x i := by
    by_contra idle
    exact old x idle ⟨a x,rfl,Or.inr (by
      rintro ⟨y,j,e,rfl⟩
      exact save N hn x idle y e)⟩
  choose f hf using all
  refine ⟨f,?_,fun x y e => N.valid e (hf x) (hf y)⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(N.localTest (f x)).eventually_eq x] with y h
  exact N.single (hf y) (h.symm ▸ hf x)

end Paper8.Fiber.Selection
