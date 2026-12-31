import LampQueries.Rates
import LampQueries.Upper

/-! # Corollary 2. Both orders with constants independent of the modulus -/
open scoped Classical
noncomputable section
namespace LampQueries
open Asymptotic

/-- For every positive defect up to 1/67108864, the two infima obey
the explicit two-sided bounds in Rates. Both models use the same constants. -/
theorem corollary2 {δ : ℝ} (pos : 0 < δ) (small : δ ≤ 1/67108864) :
    Rates (fun u => Rank u δ) δ ∧
    ∀ m : ℕ, 2 ≤ m → Rates (fun p : X → Fin m => Cyclic p δ) δ := by
  have large := (sizes pos small).1
  obtain ⟨u,F,locality,_,rank,cyclic,logF,cost⟩ := theorem1_upper pos (by linarith)
  constructor
  · exact rates pos small (fun _ h => (Rank.hard h pos rfl large).1) rank locality logF cost
  intro m hm
  obtain ⟨a,b⟩ := cyclic m hm
  exact rates pos small (fun _ h => Cyclic.hard h hm pos rfl large) a b logF cost

end LampQueries
