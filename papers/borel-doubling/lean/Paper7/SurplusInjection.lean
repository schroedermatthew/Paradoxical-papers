import Paper7.PairTheoremB

/-!
# Paper 7, §8.1. Baire-one words directly from the clopen injection

The surplus construction only supplies a clopen injection. The launch and
subdivision steps use its injectivity and the finiteness of its image.
-/

noncomputable section
open Classical Filter

namespace Paper7.Pairing

variable {J G X : Type} [Group G] [MulAction G X] {n : ℕ}
  [Fintype J] [LinearOrder J]

/-- The padded variant using only a clopen injection. -/
theorem theoremB_a_padded_of_injection [TopologicalSpace X] [CompactSpace X]
    (s : J → G) (j : J) (hj : s j = 1)
    (hgen : ∀ u : G, ∃ l : List J, (l.map s).prod = u)
    (hg : ∀ u : G, Continuous (fun x : X => u • x)) (l : Code G X (n+1) n)
    (hm : IsLocallyConstant l) (hi : Function.Injective (dispatch l)) :
    ∃ w : X → Word J, (∃ v : ℕ → X → Word J, (∀ m, IsLocallyConstant (v m)) ∧
        ∀ x, ∀ᶠ m in atTop, v m x = w x) ∧
      Function.Involutive (fun x => eval (moves s) (w x) x) ∧
      ∀ x, eval (moves s) (w x) x ≠ x := by
  let := hm.range_finite.fintype
  let e := (Fintype.equivFin (Set.range l)).symm
  let L := fromPacking l e hi
  obtain ⟨d, P, p, hp⟩ := paths_of_generators (X := X) s j hj hgen (labels l e)
  have hb : ∀ i, Continuous (moves (labels l e) i (X := X)).symm :=
    fun i => hg (labels l e i)⁻¹
  have hd : IsLocallyConstant L.d := packet_local l e hm
  refine P.match_baire_one L.arrow L.rank (fun i t => by rw [hp]; exact hg _)
    (fun i => hg (s i)) (fun i => hg (s i)⁻¹)
    (fun m x => (L.guess m x, L.time m x))
    (fun m => (L.guess_local hb hd m).prodMk (L.time_local hb hd m)) ?_ L.strictly_increases
  intro x
  filter_upwards [L.stabilizes x, eventually_ge_atTop (L.rank x)] with m ha hr
  exact Prod.ext ha (L.time_eq x hr)

local instance paddedOrder : LinearOrder (Option J) :=
  inferInstanceAs (LinearOrder (WithTop J))

/-- §8.2. Discard padding, leaving words in the original generators. -/
theorem theoremB_a_baire_of_injection [TopologicalSpace X] [CompactSpace X]
    (s : J → G) (hgen : ∀ u : G, ∃ l : List J, (l.map s).prod = u)
    (hg : ∀ u : G, Continuous (fun x : X => u • x)) (l : Code G X (n+1) n)
    (hm : IsLocallyConstant l) (hinj : Function.Injective (dispatch l)) :
    ∃ w : X → Word J, (∃ v : ℕ → X → Word J, (∀ m, IsLocallyConstant (v m)) ∧
        ∀ x, ∀ᶠ m in atTop, v m x = w x) ∧
      Function.Involutive (fun x => eval (moves s) (w x) x) ∧
      ∀ x, eval (moves s) (w x) x ≠ x := by
  obtain ⟨w,⟨v,hv,he⟩,hi,hf⟩ :=
    theoremB_a_padded_of_injection (pad s) none rfl (pad_gen s hgen) hg l hm hinj
  refine ⟨erase ∘ w, ⟨fun m => erase ∘ v m, fun m => (hv m).comp erase, ?_⟩, ?_⟩
  · intro x
    filter_upwards [he x] with m hm
    exact congrArg erase hm
  · simp only [Function.comp_apply, eval_erase]
    exact ⟨hi, hf⟩

end Paper7.Pairing

