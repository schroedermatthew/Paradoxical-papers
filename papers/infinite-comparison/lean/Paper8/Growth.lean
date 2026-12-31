import Paper8.GrowthDefs
import Paper8.GreedyDefs

/-! Section 4.2. Pack the differences counted by the greedy test into
a larger word ball. The exponent and L are fixed before the translating
kernel element c is chosen. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8
namespace Growth

variable {G Q X : Type} [Group G] [Group Q] [MulAction G X]
  {π : G →* Q} {F S : Finset G} {C U : Set X} {c : G} {l L : ℕ}

lemma diff_card (π : G →* Q) (F : Finset G) : (kernelDiff π F).card ≤ F.card^2 := by
  unfold kernelDiff Greedy.diffs
  exact card_image_le.trans ((card_filter_le _ _).trans_eq (by rw [card_product,sq]))

lemma diff_kernel {g : G} (h : g ∈ kernelDiff π F) : π g = 1 := by
  obtain ⟨d,_,b,_,e,rfl⟩ := mem_kernelDiff.mp h
  rw [map_mul,map_inv,e,inv_mul_cancel]

lemma label (hs : ∀ s ∈ S, π s = 1) {d : G} (hd : d ∈ F * wordBall S l) :
    π d ∈ F.image π := by
  obtain ⟨f,hf,m,hm,rfl⟩ := mem_mul.mp hd
  rw [map_mul,wordBall.kernel π hs hm,mul_one]
  exact mem_image_of_mem _ hf

/-- A difference of two words with the same label is the product of
an inverse ball word, one of the original differences, and a ball word. -/
lemma diff_ball (hs : ∀ s ∈ S, π s = 1) (hin : kernelDiff π F ⊆ S)
    {g : G} (hg : g ∈ kernelDiff π (F * wordBall S l)) :
    g ∈ wordBall S (l+1+l) := by
  obtain ⟨d,hd,b,hb,he,rfl⟩ := mem_kernelDiff.mp hg
  obtain ⟨a,ha,u,hu,rfl⟩ := mem_mul.mp hd
  obtain ⟨t,ht,v,hv,rfl⟩ := mem_mul.mp hb
  rw [map_mul,map_mul,wordBall.kernel π hs hu,wordBall.kernel π hs hv,mul_one,mul_one] at he
  have hem : a⁻¹*t ∈ S := hin (mem_kernelDiff.mpr ⟨a,ha,t,ht,he,rfl⟩)
  simpa only [mul_inv_rev,mul_assoc] using
    wordBall.mul (wordBall.mul (wordBall.inv hu) (wordBall.generator hem)) hv

/-- Every m supplies at least one pair (f,fm) with fm sending x into C. -/
lemma choices (hf : ReturnCover F C) (B : Finset G) (x : X) :
    B.card ≤ F.card * ((F * B).filter fun d => d • x ∈ C).card := by
  let A := (F * B).filter fun d => d • x ∈ C
  let w (z : G × G) := z.1⁻¹ * z.2
  have sub : B ⊆ (F ×ˢ A).image w := by
    intro m hm
    obtain ⟨f,hmem,e⟩ := hf (m • x)
    have ha : f*m ∈ A := mem_filter.mpr
      ⟨mem_mul.mpr ⟨f,hmem,m,hm,rfl⟩,by rw [mul_smul]; exact e⟩
    exact mem_image.mpr ⟨(f,f*m),mem_product.mpr ⟨hmem,ha⟩,inv_mul_cancel_left _ _⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_product _ _))

/-- The disjointness hypothesis concerns the action on U, not the size
of any stabilizer. It distinguishes the powers before cancellation. -/
lemma packing (hs : ∀ s ∈ S, π s = 1) (hin : kernelDiff π F ⊆ S) (hc : c ∈ S)
    (hl : L ≤ l) (hd : ∀ i j : Fin L, ∀ x ∈ U, ∀ y ∈ U, c^i.val • x = c^j.val • y → i = j)
    (x : X) :
    L * ((kernelDiff π (F * wordBall S l)).filter fun g => g • x ∈ U).card ≤
      (wordBall S (4*l)).card := by
  let A := (kernelDiff π (F * wordBall S l)).filter fun g => g • x ∈ U
  let w (z : Fin L × G) := c^z.1.val * z.2
  have sub : (univ ×ˢ A).image w ⊆ wordBall S (4*l) := by
    intro y hy
    obtain ⟨⟨s,g⟩,hm,rfl⟩ := mem_image.mp hy
    have hg := (mem_filter.mp (mem_product.mp hm).2).1
    exact wordBall.mono (by have := s.isLt; omega)
      (wordBall.mul (wordBall.power hc s.val) (diff_ball hs hin hg))
  have inj : Set.InjOn w (↑((univ : Finset (Fin L)) ×ˢ A) : Set (Fin L × G)) := by
    rintro ⟨s,g⟩ hg ⟨t,v⟩ hv e
    have hx : g • x ∈ U := (mem_filter.mp (mem_product.mp hg).2).2
    have hy : v • x ∈ U := (mem_filter.mp (mem_product.mp hv).2).2
    change c^s.val * g = c^t.val * v at e
    have he := hd s t _ hx _ hy (by rw [← mul_smul,← mul_smul,e])
    subst t
    exact Prod.ext rfl (mul_left_cancel e)
  have he := card_le_card sub
  rw [card_image_of_injOn inj,card_product,card_univ,Fintype.card_fin] at he
  exact he

end Growth

/-- The strict inequality in (4) for a separated family of powers in
the kernel. The fixed label set is π(F), independent of c and U. -/
theorem growth_count {G Q X : Type} [Group G] [Group Q] [MulAction G X]
    (π : G →* Q) {b : ℕ → ℕ} (hg : PolyKernel π b)
    {F : Finset G} {C : Set X} (hf : ReturnCover F C)
    {L : ℕ} (hL : 4^(b (F.card^2+1)+1)*F.card < L) {c : G} (hc : π c = 1)
    {U : Set X} (hd : ∀ i j : Fin L, ∀ x ∈ U, ∀ y ∈ U, c^i.val • x = c^j.val • y → i=j) :
    ∃ D : Finset G, (∀ d ∈ D, π d ∈ F.image π) ∧ ∀ x : X,
      ((kernelDiff π D).filter fun g => g • x ∈ U).card < (D.filter fun d => d • x ∈ C).card := by
  let S := insert c (kernelDiff π F)
  have cardS : S.card ≤ F.card^2+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (Growth.diff_card π F) 1)
  have hs (s : G) (he : s ∈ S) : π s = 1 := by
    rcases mem_insert.mp he with rfl|e
    · exact hc
    · exact Growth.diff_kernel e
  obtain ⟨l,hl,upper⟩ := hg.radius cardS hs (show 0 < L by omega)
  let D := F * wordBall S l
  refine ⟨D,fun _ he => Growth.label hs he,fun x => ?_⟩
  let B := (kernelDiff π D).filter fun g => g • x ∈ U
  let A := D.filter fun d => d • x ∈ C
  have pack : L * B.card ≤ (wordBall S (4*l)).card :=
    Growth.packing hs (subset_insert _ _) (mem_insert_self _ _) hl hd x
  have lo : (wordBall S l).card ≤ F.card * A.card := Growth.choices hf _ x
  have pos : 0 < A.card := Nat.pos_of_ne_zero fun e => by
    rw [e,mul_zero] at lo
    exact (wordBall.pos S l).not_ge lo
  apply Nat.lt_of_mul_lt_mul_left (a := L)
  calc
    L * B.card ≤ (wordBall S (4*l)).card := pack
    _ ≤ 4^(b (F.card^2+1)+1) * (wordBall S l).card := upper
    _ ≤ 4^(b (F.card^2+1)+1) * (F.card * A.card) := Nat.mul_le_mul_left _ lo
    _ < L * A.card := by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hL pos

end Paper8
