import Paper9.TowerWindows
import Paper9.TowerWindowPack
import Paper9.CutSelect
import Paper9.TowerSmooth

/-! §7.2. Strict clopen comparison from the finite-sheet theorem,
and the clopen case of the smoothing estimate in Lemma 19. -/

open Set MeasureTheory
namespace Paper9.Tower
open Cut
variable {G X : Type} [Group G] [Countable G] [MulAction G X]
    [MetricSpace X] [CompactSpace X] [TotallyDisconnectedSpace X]
    [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X]

theorem strict_comparison (am : Amenable G) : Strict G X := by
  intro A B a b h
  obtain ⟨F,ne,lt⟩ := strict_window am a b h
  obtain ⟨p⟩ := window_pack ne a b lt
  let n := F.card * F.card
  have pos := Finset.card_pos.mpr ne
  apply clopen_packs.mp
  apply comparison am clopen_law A B a b n (Nat.mul_pos pos pos)
  apply clopen_packs.mpr
  have s : Fintype.card (Fin (n+1)) ≤ Fintype.card (Src F) := by
    simp only [n,Src,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.mul_add,Nat.mul_one]
    omega
  have t : Fintype.card (Dst F) ≤ Fintype.card (Fin n) := by
    simp only [n,Dst,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,le_refl]
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le s
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le t
  exact ⟨p.relabel u v⟩

/-- The clopen case used for Theorem E. -/
theorem smoothing [Nonempty X] [PerfectSpace X] (am : Amenable G)
    (hm : MulAction.IsMinimal G X) (cap : Capture G X) : Smoothing G X :=
  smooth_of_strict hm cap (strict_comparison am)

end Paper9.Tower
