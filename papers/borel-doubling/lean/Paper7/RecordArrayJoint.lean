import Paper7.RecordArray
import Paper7.RecordArrayRoot

/-!
# Paper 7, §12.5. Joint transfer at one base point

Every walk and every finite record starts at the image of the same
rooted tree. In particular the threshold and the base point are fixed
before either a profile or a finite or infinite bit sequence is chosen.
-/

open Function Set

namespace Paper7.Barrier

variable {C Y Z : Type} {s : C → Y → Y} {d : Y → ℕ} {P : Y → Y} {B : ℕ} {x : Y}
  {t : C → Z → Z} {q : Z → ℕ} {Q : Z → Z}

theorem ProfilesAt.map (h : ProfilesAt s d B x) (φ : Y → Z)
    (step : ∀ i y, φ (s i y) = t i (φ y)) (dist : ∀ y, q (φ y) = d y) :
    ProfilesAt t q B (φ x) := by
  intro a ha
  obtain ⟨y,hy,hs,hb⟩ := h a ha
  refine ⟨φ ∘ y,congrArg φ hy,?_,?_⟩
  · intro j
    obtain ⟨i,hi⟩ := hs j
    exact ⟨i,(step i _).symm.trans (congrArg φ hi)⟩
  · intro j
    rw [comp_apply,dist]
    exact hb j

theorem ProfilesAt.binary (h : ProfilesAt s d B x) (bits : ℕ → Bool) :
    ∃ y : ℕ → Y, y 0 = x ∧ (∀ j, ∃ i, s i (y j) = y (j+1)) ∧
      ∀ j, B < d (y (B+1 + 2*(B+1)*j)) ↔ bits j = true := by
  obtain ⟨y,hy,hs,hb⟩ := h _ (pulse_profile (B := B+1) (by omega) bits)
  exact ⟨y,hy,hs,fun j => pulse_test bits j _ (hb _).1 (hb _).2⟩

theorem RecordsAt.map (h : RecordsAt s d P B x) (φ : Y → Z) (hi : Injective φ)
    (step : ∀ i y, φ (s i y) = t i (φ y)) (dist : ∀ y, q (φ y) = d y)
    (iter : ∀ y r, Q^[r] (φ y) = φ (P^[r] y)) : RecordsAt t q Q B (φ x) := by
  intro m
  obtain ⟨y,inj,hw,test⟩ := h m
  refine ⟨φ ∘ y,hi.comp inj,?_,?_⟩
  · intro b
    obtain ⟨w,hl,he⟩ := hw b
    exact ⟨w,hl,by rw [← Complete.word_map φ step,he]; rfl⟩
  · intro b i
    rw [comp_apply,iter,dist]
    exact test b i

theorem JointAt.map (h : JointAt s d P B x) (φ : Y → Z) (hi : Injective φ)
    (step : ∀ i y, φ (s i y) = t i (φ y)) (dist : ∀ y, q (φ y) = d y)
    (iter : ∀ y r, Q^[r] (φ y) = φ (P^[r] y)) : JointAt t q Q B (φ x) :=
  ⟨h.1.map φ step dist,h.2.map φ hi step dist iter⟩

/-- The image of the record map consists of exactly 2^m distinct points,
all reached by words of the stated length from the same base point. -/
theorem RecordsAt.count (h : RecordsAt s d P B x) (m : ℕ) :
    ∃ A : Finset Y, A.card = 2^m ∧ ∀ z ∈ A, ∃ w : List C,
      w.length = 2*(B+1)*m ∧ w.foldr s x = z := by
  classical
  obtain ⟨y,hi,hw,_⟩ := h m
  refine ⟨Finset.univ.image y,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hi]
    simp
  · intro z hz
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hz
    exact hw b

end Paper7.Barrier

open Paper7.Barrier Paper7.Threshold
open Paper7.Arrays.Example (T)

namespace Paper7.TreeGame

variable {n d : ℕ} [NeZero n]

/-- Formal input to the joint array transfer. -/
def TreeRecordInput (n d : ℕ) [NeZero n] : Prop :=
  ∀ (F : X n → X n) (_ : Within n d F) (hc : Barrier.Complete turn (range F)ᶜ),
    ∃ (B : ℕ) (x : X n), JointAt turn hc.dist Port.Reader.parent B x

/-- Transfer at the designated root of any restriction with the correct
range, retaining all the exact words and all reader iteration counts. -/
theorem array_joint_at {f : T n → T n} (h : Within n d f)
    {F : X n → X n} (hc : Barrier.Complete turn (range F)ᶜ)
    (eq : range F = phi ⁻¹' range f) {B : ℕ} {x : X n}
    (hx : JointAt turn hc.dist Port.Reader.parent B x) :
    JointAt (move n) h.complete.dist ArrayReader.parent B (phi x) := by
  have acts (i : Palette n) (y : X n) : phi (turn i y) = move n i (phi y) := phi_turn i y
  have er : (range F)ᶜ = phi ⁻¹' (range f)ᶜ := by rw [eq]; rfl
  exact hx.map phi phi_injective acts (hc.dist_map h.complete phi acts er) ArrayReader.iterate_phi

/-- §12.5 on the array space, now with a single starting point for both
the distance profiles and the finite binary records. -/
theorem array_joint {f : T n → T n} (h : Within n d f) (tree : TreeRecordInput n d) :
    ∃ (B : ℕ) (x : T n), JointAt (move n) h.complete.dist ArrayReader.parent B x := by
  obtain ⟨F,hF,_,eq⟩ := restrict_compression h
  have acts (i : Palette n) (y : X n) : phi (turn i y) = move n i (phi y) := phi_turn i y
  have hc : Barrier.Complete turn (range F)ᶜ := by
    rw [eq]
    exact h.complete.pull phi acts
  obtain ⟨B,x,hx⟩ := tree F hF hc
  exact ⟨B,phi x,array_joint_at h hc eq hx⟩

end Paper7.TreeGame
