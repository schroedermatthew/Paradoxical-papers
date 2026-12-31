import Mathlib.Data.Set.Card
import Paper8.GrowthBridge

/-! §4.2. Degree zero is precisely local finiteness of the kernel.
No uniform bound on the orders of finite subgroups is required. -/

open Finset
open scoped Classical Pointwise
namespace Paper8

variable {G Q : Type} [Group G] [Group Q]

theorem degree_zero_iff (π : G →* Q) : PolyKernel π (fun _ => 0) ↔ LocalKernel π := by
  constructor
  · intro h S hs
    obtain ⟨C,hC⟩ := h S.card S le_rfl hs
    by_contra inf
    obtain ⟨T,hT,size⟩ := Set.Infinite.exists_subset_card_eq inf (C+1)
    choose r hr using fun t : T => wordBall.of_closure (hT t.property)
    let n := univ.sup r + 1
    have sub : T ⊆ wordBall S n := by
      intro x hx
      let t : T := ⟨x,hx⟩
      exact wordBall.mono ((le_sup (f := r) (mem_univ t)).trans (Nat.le_succ _)) (hr t)
    have bound : T.card ≤ C := by
      simpa using (card_le_card sub).trans (hC n (Nat.succ_pos _))
    omega
  · exact LocalKernel.polyKernel

end Paper8
