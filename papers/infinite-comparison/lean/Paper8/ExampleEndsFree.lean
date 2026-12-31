import Paper8.ExampleFixed
import Paper8.ExampleEndsMeasure

/-! §10.1. An open subset of the two fixed ends would give a finite
return cover by translates of a pair. The boundary is infinite because
it admits no invariant probability. -/

open Paper8.Plane
namespace Paper8.Ends

theorem topologically_free (g : Q) (ne : g ≠ 1) (O : Set Space) (ho : IsOpen O)
    (hn : O.Nonempty) : ∃ x ∈ O, g • x ≠ x := by
  by_contra! bad
  obtain ⟨x,y,_,fixed⟩ := two_fixed g ne
  obtain ⟨F,hF⟩ := exists_return_cover ((minimal_iff_hits _ _).mp minimal) ho hn
  let : Infinite Space := no_invariant.infinite
  apply (Set.infinite_univ (α := Space))
  refine ((Set.finite_range fun d : F => d.val⁻¹ • x).union
    (Set.finite_range fun d : F => d.val⁻¹ • y)).subset ?_
  intro z _
  obtain ⟨d,hd,hz⟩ := hF z
  rcases (fixed _).mp (bad _ hz) with e|e
  · exact Or.inl ⟨⟨d,hd⟩,by change d⁻¹ • x = z; rw [← e,inv_smul_smul]⟩
  · exact Or.inr ⟨⟨d,hd⟩,by change d⁻¹ • y = z; rw [← e,inv_smul_smul]⟩

end Paper8.Ends
