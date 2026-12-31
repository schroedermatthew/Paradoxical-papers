import Paper8.Growth

/-! Section 4.2. Use arbitrary words in a finite generating set to pack
the differences that meet the source. The degree bound is fixed before
the words are chosen. Their lengths affect only the starting radius. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8

variable {G Q X : Type} [Group G] [Group Q] [MulAction G X]

lemma wordBall.of_closure {S : Finset G} {x : G}
    (hx : x ∈ Subgroup.closure (S : Set G)) : ∃ n, x ∈ wordBall S n := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact ⟨1, wordBall.generator hx⟩
  | one => exact ⟨0, wordBall.one S 0⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    exact ⟨m+n,wordBall.mul hm hn⟩
  | inv x _ hx =>
    obtain ⟨n,hn⟩ := hx
    exact ⟨n,wordBall.inv hn⟩

/-- The common radius l exceeds the length of every packing word.
At each x, the products wᵢ g distinguish the pairs (i,g) by testing
membership of g x in U before left cancellation. -/
lemma Growth.pack_words {π : G →* Q} {F T : Finset G} {L l : ℕ} {U : Set X}
    (ht : ∀ t ∈ T, π t = 1) (hin : kernelDiff π F ⊆ T)
    (w : Fin L → G) (hw : ∀ i, ∃ n < l, w i ∈ wordBall T n)
    (hd : ∀ i j : Fin L, ∀ x ∈ U, ∀ y ∈ U, w i • x = w j • y → i = j)
    (x : X) :
    L * ((kernelDiff π (F * wordBall T l)).filter fun g => g • x ∈ U).card ≤
      (wordBall T (4*l)).card := by
  let A := (kernelDiff π (F * wordBall T l)).filter fun g => g • x ∈ U
  let f (z : Fin L × G) := w z.1 * z.2
  have sub : (univ ×ˢ A).image f ⊆ wordBall T (4*l) := by
    intro z hz
    obtain ⟨⟨i,g⟩,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨n,hn,he⟩ := hw i
    have hg := (mem_filter.mp (mem_product.mp hm).2).1
    exact wordBall.mono (by omega) (wordBall.mul he (Growth.diff_ball ht hin hg))
  have inj : Set.InjOn f (↑((univ : Finset (Fin L)) ×ˢ A) : Set (Fin L × G)) := by
    rintro ⟨i,g⟩ hg ⟨j,h⟩ hh e
    have hx : g • x ∈ U := (mem_filter.mp (mem_product.mp hg).2).2
    have hy : h • x ∈ U := (mem_filter.mp (mem_product.mp hh).2).2
    change w i * g = w j * h at e
    obtain rfl := hd i j _ hx _ hy (by rw [← mul_smul,← mul_smul,e])
    exact Prod.ext rfl (mul_left_cancel e)
  have h := card_le_card sub
  rw [card_image_of_injOn inj,card_product,card_univ,Fintype.card_fin] at h
  exact h

/-- The strict greedy test for a finite family of separated words from
a kernel subgroup. The target labels stay in π(F), independently of the
generators, the packing words and the eventual radius. -/
theorem growth_packing (π : G →* Q) {b : ℕ → ℕ} (hg : PolyKernel π b)
    {F : Finset G} {C : Set X} (hf : ReturnCover F C)
    {S : Finset G} (hs : ∀ s ∈ S, π s = 1) {L : ℕ}
    (hL : 4^(b (F.card^2+S.card)+1)*F.card < L)
    (w : Fin L → G) (hw : ∀ i, w i ∈ Subgroup.closure (S : Set G))
    {U : Set X} (hd : ∀ i j : Fin L, ∀ x ∈ U, ∀ y ∈ U, w i • x = w j • y → i=j) :
    ∃ D : Finset G, (∀ d ∈ D, π d ∈ F.image π) ∧ ∀ x : X,
      ((kernelDiff π D).filter fun g => g • x ∈ U).card < (D.filter fun d => d • x ∈ C).card := by
  let T := kernelDiff π F ∪ S
  have hcard : T.card ≤ F.card^2+S.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (Growth.diff_card π F) _)
  have ht (t : G) (h : t ∈ T) : π t = 1 :=
    (mem_union.mp h).elim Growth.diff_kernel (hs t)
  have sub : (S : Set G) ⊆ (T : Set G) := fun _ h => mem_union_right _ h
  choose r hr using fun i => wordBall.of_closure (Subgroup.closure_mono sub (hw i))
  obtain ⟨l,hl,upper⟩ := hg.radius hcard ht (Nat.succ_pos (univ.sup r))
  have hlen (i) : ∃ n < l, w i ∈ wordBall T n :=
    ⟨r i, lt_of_le_of_lt (le_sup (f := r) (mem_univ i)) hl, hr i⟩
  let D := F * wordBall T l
  refine ⟨D,fun _ he => Growth.label ht he,fun x => ?_⟩
  let B := (kernelDiff π D).filter fun g => g • x ∈ U
  let A := D.filter fun d => d • x ∈ C
  have lo : (wordBall T l).card ≤ F.card * A.card := Growth.choices hf _ x
  have pos : 0 < A.card := Nat.pos_of_ne_zero fun e => by
    rw [e,mul_zero] at lo
    exact (wordBall.pos T l).not_ge lo
  apply Nat.lt_of_mul_lt_mul_left (a := L)
  calc
    L * B.card ≤ (wordBall T (4*l)).card :=
      Growth.pack_words ht subset_union_left w hlen hd x
    _ ≤ 4^(b (F.card^2+S.card)+1) * (wordBall T l).card := upper
    _ ≤ 4^(b (F.card^2+S.card)+1) * (F.card * A.card) := Nat.mul_le_mul_left _ lo
    _ < L * A.card := by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hL pos

end Paper8
