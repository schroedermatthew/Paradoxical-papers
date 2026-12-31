import Paper8.ExampleFixed

/-! Verify the boundary action in the infinite reduced word model.
The transported action is specified completely by the usual one-letter
concatenation and cancellation rules. -/

noncomputable section
open Paper8.Plane
namespace Paper8.Ends

/-- An action directly on infinite reduced words. -/
@[instance_reducible] def wordAction : MulAction Q Words where
  smul g w := boundary (g • boundary.symm w)
  one_smul w := by
    change boundary ((1:Q) • boundary.symm w) = w
    rw [one_smul,boundary.apply_symm_apply]
  mul_smul g h w := by
    change boundary ((g*h) • boundary.symm w) =
      boundary (g • boundary.symm (boundary (h • boundary.symm w)))
    rw [boundary.symm_apply_apply,mul_smul]

local instance : MulAction Q Words := wordAction

theorem boundary_equivariant (g : Q) (x : Space) : boundary (g • x) = g • boundary x := by
  change _ = boundary (g • boundary.symm (boundary x))
  rw [boundary.symm_apply_apply]

/-- If the incoming letter would cancel, remove the first letter.
Otherwise insert it and keep the entire original word as the tail. -/
theorem word_action_rule (l : Letter) (w : Words) :
    (w.val 0 = flip l → ∀ n, (step l • w).val n = w.val (n+1)) ∧
    (w.val 0 ≠ flip l → (step l • w).val 0 = l ∧
      ∀ n, (step l • w).val (n+1) = w.val n) := by
  obtain ⟨x,rfl⟩ := boundary.surjective w
  rw [← boundary_equivariant]
  exact ⟨cancel x l,prepend x l⟩

theorem word_action_continuous : ContinuousConstSMul Q Words := by
  constructor
  intro g
  exact boundary.continuous.comp ((continuous_const_smul g).comp boundary.symm.continuous)

theorem word_action_minimal : MulAction.IsMinimal Q Words := by
  apply (minimal_iff_hits _ _).mpr
  intro w O ho hn
  obtain ⟨x,rfl⟩ := boundary.surjective w
  obtain ⟨g,hg⟩ := (minimal_iff_hits _ _).mp minimal x (boundary ⁻¹' O)
    (ho.preimage boundary.continuous) (hn.preimage boundary.surjective)
  exact ⟨g,by rw [← boundary_equivariant]; exact hg⟩

/-- In the reduced word model itself every nonidentity matrix
fixes exactly two infinite words. -/
theorem fixed_words_ncard (g : Q) (hne : g ≠ 1) :
    {w : Words | g • w = w}.ncard = 2 := by
  obtain ⟨x,y,ne,eq⟩ := two_fixed g hne
  refine Set.ncard_eq_two.mpr ⟨boundary x,boundary y,fun e => ne (boundary.injective e),?_⟩
  ext w
  obtain ⟨z,rfl⟩ := boundary.surjective w
  simp only [Set.mem_ofPred_eq,← boundary_equivariant,boundary.injective.eq_iff,eq,
    Set.mem_insert_iff,Set.mem_singleton_iff]

end Paper8.Ends
