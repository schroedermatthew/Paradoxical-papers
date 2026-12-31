import Paper7.RecordArrayReader

/-!
# Paper 7, §12.5. Transfer of binary records from rooted trees to arrays

Restriction identifies the distance functions on the embedded space.
The parent reader commutes with the embedding, so all the tests use the
same threshold, words, bit order, base point and iteration counts.
-/

open Function Set
open Paper7.Threshold Paper7.Barrier
open Paper7.Arrays.Example (Γ T)

namespace Paper7.TreeGame

variable {n d : ℕ} [NeZero n]

/-- Theorem 2 and the binary record assertion, with the specified continuous
reader on *all* arrays. The hypothesis concerns the rooted space alone. -/
theorem array_distance_and_records {f : T n → T n} (h : Within n d f)
    (tree : ∀ (F : X n → X n) (_ : Within n d F)
        (hc : Barrier.Complete turn (range F)ᶜ),
      ∃ B : ℕ, Tracks turn hc.dist B ∧
        ∃ x : X n, ∀ m : ℕ, ∃ y : (Fin m → Bool) → X n, Injective y ∧
          (∀ b, ∃ w : List (Palette n), w.length = 2*(B+1)*m ∧ w.foldr turn x = y b) ∧
          ∀ b (i : Fin m), B < hc.dist
            (Port.Reader.parent^[B+1 + 2*(B+1)*(m-1-i.val)] (y b)) ↔ b i = true) :
    ∃ B : ℕ, Tracks (move n) h.complete.dist B ∧
      Continuous (ArrayReader.parent (n := n)) ∧
      (∀ z : T n, ∃ g : Γ n, g • z = ArrayReader.parent z) ∧
      ∃ x : T n, ∀ m : ℕ, ∃ y : (Fin m → Bool) → T n, Injective y ∧
        (∀ b, ∃ w : List (Palette n), w.length = 2*(B+1)*m ∧ w.foldr (move n) x = y b) ∧
        ∀ b (i : Fin m), B < h.complete.dist
          (ArrayReader.parent^[B+1 + 2*(B+1)*(m-1-i.val)] (y b)) ↔ b i = true := by
  obtain ⟨F,hF,_,eq⟩ := restrict_compression h
  have acts (i : Palette n) (x : X n) : phi (turn i x) = move n i (phi x) := phi_turn i x
  have er : (range F)ᶜ = phi ⁻¹' (range f)ᶜ := by rw [eq]; rfl
  have hc : Barrier.Complete turn (range F)ᶜ := by
    rw [er]
    exact h.complete.pull phi acts
  have dist := hc.dist_map h.complete phi acts er
  obtain ⟨B,tr,x,records⟩ := tree F hF hc
  refine ⟨B,tr.map phi acts dist,ArrayReader.cont,ArrayReader.moves,phi x,fun m => ?_⟩
  obtain ⟨y,hi,hw,test⟩ := records m
  refine ⟨phi ∘ y,phi_injective.comp hi,?_,?_⟩
  · intro b
    obtain ⟨w,hl,he⟩ := hw b
    exact ⟨w,hl,by rw [← Complete.word_map phi acts,he]; rfl⟩
  · intro b i
    rw [comp_apply,ArrayReader.iterate_phi,dist]
    exact test b i

end Paper7.TreeGame
