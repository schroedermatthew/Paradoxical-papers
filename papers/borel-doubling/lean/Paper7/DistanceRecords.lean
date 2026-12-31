import Paper7.DistanceTheorem
import Paper7.RecordArrayJoint

/-! # Paper 7, §12.5. Theorem 2 with one root for the walks and binary records -/

open Paper7.Barrier Paper7.Threshold
open Paper7.Arrays.Example (Γ T)
open Function Set
namespace Paper7.TreeGame
open scoped Port
variable {n d : ℕ} [NeZero n]

/-- Each physical ray is given by the successive reduced legal words in
one fixed tree. The reader is independent of the compression. -/
theorem rooted_records (hn : 2 ≤ n) {f : X n → X n} (hf : Within n d f)
    (h : Barrier.Complete turn (range f)ᶜ) :
    ∃ (B : ℕ) (root : X n), JointAt turn h.dist Port.Reader.parent B root ∧
      ∀ a, Profile a → ∃ c : ℕ → Palette n, Injective (prefixPath c) ∧
        ∀ j, let x := (prefixPath c j).foldr turn root
             Paper2.Rooted.Path turn root (prefixPath c j) ∧ c j ∈ (star x).inc ∧
               a j + 1 ≤ h.dist x ∧ h.dist x ≤ a j + B := by
  obtain ⟨K,μ,hμ,L,I,read,inc⟩ := sampled hn f hf.1 hf.2.1 _ hf.moves h
  obtain ⟨x,hx,h0⟩ := I.empty_type
  exact ⟨K+2,I.pt x,I.joint_at h.distance _ read hx h0,
    physical_from_root I h.distance inc x hx h0⟩

theorem tree_records (hn : 2 ≤ n) (d : ℕ) : TreeRecordInput n d := by
  intro F a h
  obtain ⟨B,x,hx,_⟩ := rooted_records hn a h
  exact ⟨B,x,hx⟩

theorem array_records (hn : 2 ≤ n) {f : T n → T n} (h : Within n d f) :
    Continuous (ArrayReader.parent (n := n)) ∧
      (∀ z : T n, ∃ g : Γ n, g • z = ArrayReader.parent z) ∧
      ∃ (B : ℕ) (x : T n), JointAt (move n) h.complete.dist ArrayReader.parent B x :=
  ⟨ArrayReader.cont,ArrayReader.moves,array_joint h (tree_records hn d)⟩

end Paper7.TreeGame
