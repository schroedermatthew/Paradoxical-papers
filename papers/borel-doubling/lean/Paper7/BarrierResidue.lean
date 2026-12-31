import Paper7.BarrierGame
import Paper7.BarrierGraft

/-! # Paper 7 §8.3. Clopen flows with constant divergence

The argument works with any abelian group as the space of residues.
At a head the contribution is positive, so the constant in the hypothesis
is the negative of the outward divergence in the paper.
-/

open Paper7.Threshold Paper7.TreeGame Classical Set

namespace Paper7.Barrier

variable {n : ℕ} {A : Type} [AddCommGroup A]

/-- The value is read at the head of the arrow. -/
def Conserves (p : Palette n → X n → A) (r : A) : Prop :=
  ∀ x, (∑ i ∈ (star x).inc, p i x) - (∑ i ∈ (star x).out, p i (turn i x)) = r

def Local (p : Palette n → X n → A) (d : ℕ) : Prop :=
  ∀ c x y, c ∈ (star x).inc → c ∈ (star y).inc → Near d c x y → p c x = p c y

omit [AddCommGroup A] in
/-- Compactness gives a uniform depth, simultaneously for all colors. -/
theorem finite_depth (p : Palette n → X n → A) (hp : ∀ c, IsLocallyConstant (p c)) :
    ∃ d, Local p d := by
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  let K : Set (X n × X n) := {z | ∃ c, p c z.1 ≠ p c z.2}
  have compact : IsCompact K := by
    have h : IsOpen Kᶜ := by
      have e : Kᶜ = ⋂ c, {z : X n × X n | p c z.1 = p c z.2} := by
        ext z
        simp [K]
      rw [e]
      apply isOpen_iInter_of_finite
      intro c
      have hc := (IsLocallyConstant.iff_continuous _).mp (hp c)
      exact (isOpen_discrete {a : A × A | a.1 = a.2}).preimage
        ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
    exact (isOpen_compl_iff.mp h).isCompact
  let U := fun w : List (Palette n) => {z : X n × X n | z.1.val w ≠ z.2.val w}
  have op (w) : IsOpen (U w) := isOpen_ne_fun
    ((continuous_apply w).comp (continuous_subtypeVal.comp continuous_fst))
    ((continuous_apply w).comp (continuous_subtypeVal.comp continuous_snd))
  have cover : K ⊆ ⋃ w, U w := by
    rintro ⟨x,y⟩ ⟨c,hc⟩
    by_contra h
    exact hc (congrArg (p c) (Subtype.ext (funext fun w =>
      by_contra fun hne => h (mem_iUnion.mpr ⟨w,hne⟩))))
  obtain ⟨F,hF⟩ := compact.elim_finite_subcover U op cover
  refine ⟨F.sup List.length + 1,fun c x y _ _ near => ?_⟩
  by_contra h
  obtain ⟨w,hw,ne⟩ := mem_iUnion₂.mp (hF (show (x,y) ∈ K from ⟨c,h⟩))
  exact ne (near.observation w (Nat.lt_succ_of_le (Finset.le_sup hw)))

private def term (p : Palette n → X n → A) (x : X n) (i : Palette n) :=
  if i ∈ (star x).inc then p i x else -p i (turn i x)

private theorem all_terms {p : Palette n → X n → A} {r : A} (h : Conserves p r) (x) :
    ∑ i ∈ (star x).inc ∪ (star x).out, term p x i = r := by
  rw [Finset.sum_union (star x).sep, ← h x, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun _ hi => ite_eq_left hi
  · exact Finset.sum_congr rfl fun _ ho => ite_eq_right (fun hi => (star x).unique hi ho)

/-- Altering the outermost layer across one edge preserves every other
incident value. Constant divergence then determines the remaining one. -/
private theorem across {p : Palette n → X n → A} {r : A} {d : ℕ}
    (h : Conserves p r) (loc : Local p (d+1))
    (c : Palette n) (x y : X n) (hc : (star x).has c)
    (same : Half (d+2) c x y) (back : Half d c (turn c x) (turn c y)) :
    term p x c = term p y c := by
  let S := (star x).inc ∪ (star x).out
  have hs : star x = star y := same.1
  have hmem : c ∈ S := Finset.mem_union.mpr hc
  have eq : ∑ i ∈ S.erase c, term p x i = ∑ i ∈ S.erase c, term p y i := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    have e : Near (d+1) i x y :=
      ⟨Near.reorient same.drop back i, same.2 i ne (Finset.mem_union.mp mem)⟩
    unfold term
    rw [← hs]
    split
    · rename_i hi
      exact loc _ _ _ hi (hs ▸ hi) e
    · rename_i hi
      have ho : i ∈ (star x).out := (Finset.mem_union.mp mem).resolve_left hi
      exact congrArg Neg.neg (loc _ _ _ ((linked x i).mp ho)
        ((linked y i).mp (hs ▸ ho)) e.flip)
  have total : ∑ i ∈ S, term p x i = ∑ i ∈ S, term p y i := by
    change (∑ i ∈ (star x).inc ∪ (star x).out, term p x i) = _
    rw [all_terms h x]
    unfold S
    rw [hs,all_terms h y]
  rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add S (term p y) hmem, eq] at total
  exact add_left_cancel total

/-- Remove one layer on each side, using an intermediate spliced tree. -/
theorem peel {p : Palette n → X n → A} {r : A} {d : ℕ}
    (h : Conserves p r) (loc : Local p (d+1)) : Local p d := by
  intro c x y hx hy near
  obtain ⟨z,hz,hzx,hzy⟩ := splice c x y hx hy
  have h₁ := across h loc c z x (.inl hz) (hzx (d+2)) ((hzy d).trans near.2.symm)
  have h₂ := across h loc c (turn c z) (turn c y) (.inr ((linked' z c).mp hz)) (hzy (d+2))
    (by rw [invol,invol]; exact (hzx d).trans near.1)
  have az : c ∉ (star (turn c z)).inc := fun ha => (star (turn c z)).unique ha ((linked' z c).mp hz)
  have ay : c ∉ (star (turn c y)).inc := fun ha => (star (turn c y)).unique ha ((linked' y c).mp hy)
  simp only [term,ite_eq_left hx,ite_eq_left hz] at h₁
  simp only [term,ite_eq_right az,ite_eq_right ay,neg_inj] at h₂
  rw [invol,invol] at h₂
  exact h₁.symm.trans h₂

/-- A single outgoing substitution equates two arbitrary color residues. -/
theorem color_constant (hn : 0 < n) (f : Palette n → A) (r : A)
    (flat : ∀ s : Star n, (∑ i ∈ s.inc, f i) - (∑ i ∈ s.out, f i) = r)
    (c : Palette n) : f c = -r := by
  have all (j : Palette n) : f j = f c := by
    let V := Finset.univ \ ({c,j} : Finset (Palette n))
    have card : n+n ≤ V.card := by
      have h := Finset.le_card_sdiff ({c,j} : Finset (Palette n)) Finset.univ
      have e := Finset.card_insert_le c ({j} : Finset (Palette n))
      simp only [Finset.card_univ,Fintype.card_fin] at h
      simp only [Finset.card_singleton] at e
      unfold V
      omega
    obtain ⟨I,O,hi,ho,hd,_,hI,hO⟩ :=
      pools (a := n) (b := n) (Finset.empty_subset V) (by simp) (by omega) card
    have same (i : Palette n) (he : i ∈ ({c,j} : Finset (Palette n))) :
        (∑ t ∈ I, f t) - (f i + ∑ t ∈ O, f t) = r := by
      have hin : i ∉ I := fun h => (Finset.mem_sdiff.mp (hI h)).2 he
      have hout : i ∉ O := fun h => (Finset.mem_sdiff.mp (hO h)).2 he
      have h := flat ⟨I,insert i O,hi,by rw [Finset.card_insert_of_notMem hout,ho],
        Finset.disjoint_insert_right.mpr ⟨hin,hd⟩⟩
      simpa [hout] using h
    exact add_right_cancel (sub_right_injective ((same j (by simp)).trans
      (same c (by simp)).symm))
  have _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s,_⟩ := (endpoints c).1
  have e := flat s
  simp only [all,Finset.sum_const,s.sizeIn,s.sizeOut,add_smul,one_smul] at e
  have eq : -f c = r := by rw [← e]; abel
  rw [← eq,neg_neg]

/-- §8.3. The clopen congruence conclusion on the concrete rooted tree
space, with no game or realization hypothesis. -/
theorem residue [NeZero n] {p : Palette n → X n → A} {r : A}
    (hp : ∀ c, IsLocallyConstant (p c)) (h : Conserves p r)
    (c : Palette n) (x : X n) (hx : c ∈ (star x).inc) : p c x = -r := by
  obtain ⟨d,hd⟩ := finite_depth p hp
  have base : Local p 0 := by
    induction d with
    | zero => exact hd
    | succ d ih => exact ih (peel h hd)
  have ex (i : Palette n) : ∃ y : X n, i ∈ (star y).inc := by
    obtain ⟨s,hs⟩ := (endpoints i).2
    obtain ⟨y,hy⟩ := all_stars s
    exact ⟨y,by rw [hy]; exact hs⟩
  choose y hy using ex
  let f := fun i => p i (y i)
  have eq (i : Palette n) (z : X n) (hi : i ∈ (star z).inc) : p i z = f i :=
    base i z (y i) hi (hy i) ⟨trivial,trivial⟩
  rw [eq c x hx]
  apply color_constant (Nat.pos_of_ne_zero (NeZero.ne n)) f r
  intro s
  obtain ⟨z,rfl⟩ := all_stars s
  rw [← h z]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => (eq i z hi).symm
  · exact Finset.sum_congr rfl fun i hi => (eq i _ ((linked z i).mp hi)).symm

/-- In particular a clopen integral flow with outward divergence k a - m
has every edge congruent to −m modulo k. -/
theorem clopen_congruence [NeZero n] {m k : ℕ} (p : Palette n → X n → ℤ)
    (hp : ∀ c, IsLocallyConstant (p c)) (a : X n → ℕ)
    (balance : ∀ x, (∑ i ∈ (star x).out, p i (turn i x)) - (∑ i ∈ (star x).inc, p i x) =
      (k:ℤ)*a x - m)
    (c : Palette n) (x : X n) (hx : c ∈ (star x).inc) :
    (p c x + m) % (k:ℤ) = 0 := by
  let q := fun i y => (p i y : ZMod k)
  have localQ (i) : IsLocallyConstant (q i) := (hp i).comp (fun z : ℤ => (z : ZMod k))
  have h : Conserves q (m : ZMod k) := by
    intro z
    have e := congrArg (fun r : ℤ => (r : ZMod k)) (balance z)
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, zero_sub] at e
    unfold q
    rw [← neg_sub, e, neg_neg]
  have hz := residue localQ h c x hx
  apply Int.emod_eq_zero_of_dvd
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_add, Int.cast_natCast]
  change q c x + (m : ZMod k) = 0
  rw [hz,neg_add_cancel]

end Paper7.Barrier
