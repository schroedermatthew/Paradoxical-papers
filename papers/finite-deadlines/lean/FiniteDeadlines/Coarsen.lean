import FiniteDeadlines.Dimension
import FiniteDeadlines.Representatives

/-! # §2.2. Projecting representatives to a noninvariant Borel subspace

For a finite set T choose a radius k containing it. In the proof of
Lemma 2 the ball of radius k+r+1 can replace the product LT. Its inverse
is itself, and two visits to that ball cost at most 2(k+r+1).
-/

namespace FiniteDeadlines
open MulAction
open scoped Classical

variable {G X : Type*} [Group G] [MulAction G X]

/-- Every finite test set fits in a ball. -/
theorem Balls.finite_radius (B : Balls G) (T : Finset G) : ∃ k, T ⊆ B.K k := by
  choose n hn using B.full
  exact ⟨T.sup n,fun g hg => B.mono (Finset.le_sup (f := n) hg) (hn g)⟩

private theorem chain_close {B : Balls G} {k l : ℕ} {x y z : X}
    (xy : B.close k x y) (yz : B.close l y z) : B.close (k+l) x z := by
  obtain ⟨g,hg,rfl⟩ := xy
  obtain ⟨h,hh,rfl⟩ := yz
  rw [Nat.add_comm]
  exact ⟨h*g,B.mul hh hg,mul_smul _ _ _⟩

private theorem back_close {B : Balls G} {k : ℕ} {x y : X}
    (xy : B.close k x y) : B.close k y x := by
  obtain ⟨g,hg,rfl⟩ := xy
  exact ⟨g⁻¹,B.inv hg,inv_smul_smul _ _⟩

variable [MeasurableSpace X] [Countable G] [MeasurableConstSMul G X]

/-- Select a point of Y among finitely many translates whenever there is
one. The fallback value is never used to join old cells. -/
theorem local_projection (A : Finset G) {Y : Set X} (borel : MeasurableSet Y)
    (ne : Y.Nonempty) :
    ∃ p : X → Y, Measurable p ∧ ∀ x : X, (∃ g ∈ A, g • x ∈ Y) →
      ∃ g ∈ A, g • x = (p x).val := by
  obtain ⟨a,onto⟩ := exists_surjective_nat G
  let hit := fun x : X => ∃ g ∈ A, g • x ∈ Y
  have mHit : Measurable hit := Measurable.exists fun g : G =>
    measurable_const.and (borel.mem.comp (measurable_const_smul g))
  let test (x : X) (n : ℕ) := (a n ∈ A ∧ a n • x ∈ Y) ∨ ¬ hit x
  have ex (x : X) : ∃ n, test x n := by
    by_cases h : hit x
    · obtain ⟨g,hg,hy⟩ := h
      obtain ⟨n,rfl⟩ := onto g
      exact ⟨n,.inl ⟨hg,hy⟩⟩
    exact ⟨0,.inr h⟩
  have index : Measurable (fun x => Nat.find (ex x)) := by
    apply measurable_find ex
    intro n
    exact ((measurable_const.and
      (borel.mem.comp (measurable_const_smul (a n)))).or mHit.not).setOf
  let v (x : X) := a (Nat.find (ex x)) • x
  have mv : Measurable v :=
    vary (f := fun n x => a n • x) index (fun _ => measurable_const_smul _)
  obtain ⟨z,hz⟩ := ne
  let q (x : X) := if hit x then v x else z
  have mq : Measurable q := Measurable.ite mHit.setOf mv measurable_const
  have ok (x : X) (h : hit x) : a (Nat.find (ex x)) ∈ A ∧ v x ∈ Y :=
    (Nat.find_spec (ex x)).resolve_right (not_not.mpr h)
  have mem (x : X) : q x ∈ Y := by
    by_cases h : hit x
    · rw [show q x = v x from ite_eq_left h]
      exact (ok x h).2
    rw [show q x = z from ite_eq_right h]
    exact hz
  exact ⟨fun x => ⟨q x,mem x⟩,mq.subtype_mk,fun x h =>
    ⟨_,(ok x h).1,(show q x = v x from ite_eq_left h).symm⟩⟩

variable [StandardBorelSpace X]

def AtScale (B : Balls G) (Y : Set X) (d r m : ℕ) :=
  MeasurableSet Y ∧ ∃ R : Setoid Y, (Measurable fun z : Y × Y => R z.1 z.2) ∧
    (∀ ⦃x y : Y⦄, R x y → B.close m x.val y.val) ∧
    ∀ x : Y, (cell R '' {y : Y | B.close r x.val y.val}).encard ≤ ↑(d+1)

/-- Lemma 2 at a prescribed scale, with explicit output radius. -/
theorem coarsen_at (B : Balls G) {Y : Set X} {d : ℕ}
    (H : Setoid X) (test : Measurable fun z : X × X => H z.1 z.2)
    (r : ℕ) (diam : ∀ ⦃x y⦄, H x y → B.close r x y) (T : Finset G)
    (k : ℕ) (into : T ⊆ B.K k) (m : ℕ)
    (dim : AtScale B Y d ((k+r+1)+(k+r+1)) m) :
    ∃ S : Setoid X, (Measurable fun z : X × X => S z.1 z.2) ∧
      (∀ ⦃x y⦄, H x y → S x y) ∧ (∀ ⦃x y⦄, S x y → B.close (r+((k+r+1)+m+(k+r+1))+r) x y) ∧
      ∀ x ∈ Y, (cell S '' ((fun g : G => g • x) '' (T : Set G))).encard ≤ ↑(d+1) := by
  rcases em Y.Nonempty with ne|ne
  swap
  · refine ⟨H,test,fun _ _ h => h,?_,fun x hx => (ne ⟨x,hx⟩).elim⟩
    intro x y h
    obtain ⟨g,hg,e⟩ := diam h
    exact ⟨g,B.mono (by omega) hg,e⟩
  have fin (x) : (cell H x).Finite := by
    apply ((B.K r).finite_toSet.image (fun g : G => g • x)).subset
    exact fun _ h => diam h
  have sub : ∀ ⦃x y⦄, H x y → orbitRel G X x y := by
    intro x y h
    obtain ⟨g,_,e⟩ := diam (H.symm h)
    exact ⟨g,e⟩
  obtain ⟨f,mf,rep,same⟩ := representatives H test fin sub
  let L := k+r+1
  let hit := fun z : X => ∃ g ∈ B.K L, g • z ∈ Y
  have mh : Measurable hit := Measurable.exists fun g : G =>
    measurable_const.and (dim.1.mem.comp (measurable_const_smul g))
  obtain ⟨p,mp,proj⟩ := local_projection (B.K L) dim.1 ne
  have near (x) (h : hit x) : B.close L x (p x).val := proj x h
  obtain ⟨R,mR,cost,over⟩ := dim.2
  let K : Setoid X := {
    r := fun x y => x = y ∨ hit x ∧ hit y ∧ R (p x) (p y)
    iseqv := by
      refine ⟨fun _ => .inl rfl,?_,?_⟩
      · rintro x y (e|⟨u,v,h⟩)
        · exact .inl e.symm
        exact .inr ⟨v,u,R.symm h⟩
      · rintro x y z (rfl|⟨u,v,h⟩) a
        · exact a
        rcases a with rfl|⟨_,w,l⟩
        · exact .inr ⟨u,v,h⟩
        exact .inr ⟨u,w,R.trans h l⟩ }
  have mk : Measurable fun z : X × X => K z.1 z.2 :=
    (measurable_fst.eq measurable_snd).or
      ((mh.comp measurable_fst).and ((mh.comp measurable_snd).and
        (mR.comp ((mp.comp measurable_fst).prodMk (mp.comp measurable_snd)))))
  have bounded {u v} (e : K u v) : B.close (L+m+L) u v := by
    rcases e with rfl|⟨hu,hv,h⟩
    · exact ⟨1,B.one _,one_smul _ _⟩
    exact chain_close (chain_close (near u hu) (cost h)) (back_close (near v hv))
  let S := K.comap f
  refine ⟨S,mk.comp ((mf.comp measurable_fst).prodMk
    (mf.comp measurable_snd)),fun _ _ h => Or.inl (same h),?_,?_⟩
  · intro x y h
    exact chain_close (chain_close (diam (rep x)) (bounded h)) (back_close (diam (rep y)))
  intro x hx
  let A := (fun g : G => g • x) '' (T : Set G)
  have loc (y) (hy : y ∈ A) : B.close L x (f y) := by
    obtain ⟨g,hg,rfl⟩ := hy
    have byG : B.close k x (g • x) := ⟨g,into hg,rfl⟩
    obtain ⟨b,hb,hf⟩ := chain_close byG (diam (rep (g • x)))
    exact ⟨b,B.mono (Nat.le_succ _) hb,hf⟩
  have sees (y) (hy : y ∈ A) : hit (f y) := by
    obtain ⟨g,hg,e⟩ := back_close (loc y hy)
    exact ⟨g,hg,by rwa [e]⟩
  apply le_trans _ (over ⟨x,hx⟩)
  apply overlap_of_labels _ _ (fun y => cell R (p (f y)))
  · exact fun y hy => ⟨_,chain_close (loc y hy) (near _ (sees y hy)),rfl⟩
  intro y hy z hz eq
  refine Or.inr ⟨sees y hy,sees z hz,?_⟩
  change p (f z) ∈ cell R (p (f y))
  rw [eq]
  exact R.refl _

/-- Lemma 2. Neither invariance of Y nor freeness of the action is needed.
All the moves in the old and new cells are bounded in the ambient metric. -/
theorem lemma2 (B : Balls G) {Y : Set X} {d : ℕ} (dim : AsdimB B Y d)
    (H : Setoid X) (test : Measurable fun z : X × X => H z.1 z.2)
    (r : ℕ) (diam : ∀ ⦃x y⦄, H x y → B.close r x y) (T : Finset G) :
    ∃ (S : Setoid X) (s : ℕ), (Measurable fun z : X × X => S z.1 z.2) ∧
      (∀ ⦃x y⦄, H x y → S x y) ∧ (∀ ⦃x y⦄, S x y → B.close s x y) ∧
      ∀ x ∈ Y, (cell S '' ((fun g : G => g • x) '' (T : Set G))).encard ≤ ↑(d+1) := by
  obtain ⟨k,into⟩ := B.finite_radius T
  obtain ⟨R,m,h⟩ := dim.2 ((k+r+1)+(k+r+1)) (by omega)
  obtain ⟨S,e⟩ := coarsen_at B H test r diam T k into m (Y := Y) (d := d) ⟨dim.1,R,h⟩
  exact ⟨S,_,e⟩

end FiniteDeadlines
