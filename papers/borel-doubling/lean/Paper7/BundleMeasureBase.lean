import Mathlib.Basic.Real.Basic

/-! # Paper 7. The countable bundle of half-open real intervals -/

namespace Paper7.Bundle

abbrev Point (I : Type) (w : I → ℝ) := {p : I × ℝ // 0 ≤ p.2 ∧ p.2 < w p.1}

end Paper7.Bundle
