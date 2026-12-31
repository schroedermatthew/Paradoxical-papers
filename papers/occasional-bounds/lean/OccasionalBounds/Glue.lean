import OccasionalBounds.Restrict

/-! # §5. Combining the product conclusions on countably many Borel pieces

An orbit uses the first piece that it meets. Each point moves there by
its first available address, keeping the parameter unchanged. Only the
first n addresses are active in the pullback of stage n. -/

open Set Filter
open scoped Classical
noncomputable section
namespace OccasionalBounds
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

namespace Gluing

/-- The piece is constant on each class. The address can vary from point to point. -/
structure Choice (D : Listing E) (Y : ℕ → X → Prop) where
  piece : X → ℕ
  addr : X → ℕ
  mp : Measurable piece
  ma : Measurable addr
  same : ∀ ⦃x y⦄, E.r x y → piece x = piece y
  hit : ∀ x, Y (piece x) (D.atIndex x (addr x))

theorem assign (D : Listing E) (Y : ℕ → X → Prop) (m : ∀ i, Measurable (Y i))
    (covers : ∀ x, ∃ i, Y i x) : Nonempty (Choice D Y) := by
  have ex (x) : ∃ i, Sat E (Y i) x := by
    obtain ⟨i, hi⟩ := covers x
    exact ⟨i, x, E.refl x, hi⟩
  let p (x : X) := Nat.find (ex x)
  have mp : Measurable p := by
    refine measurable_find ex fun i => ?_
    exact (D.some (p := fun _ y => Y i y) measurable_id fun _ hg => (m i).comp hg).setOf
  have le (x y : X) (e : E.r x y) : p x ≤ p y := by
    obtain ⟨z, r, h⟩ := Nat.find_spec (ex y)
    exact Nat.find_min' (ex x) ⟨z, E.trans e r, h⟩
  have reach (x) : ∃ k, Y (p x) (D.atIndex x k) := by
    obtain ⟨y, e, hy⟩ := Nat.find_spec (ex x)
    obtain ⟨k, rfl⟩ := D.locate e
    exact ⟨k, hy⟩
  refine ⟨⟨p, fun x => Nat.find (reach x), mp, measurable_find reach ?_,
    fun {x y} e => le_antisymm (le x y e) (le y x (E.symm e)), fun x => Nat.find_spec (reach x)⟩⟩
  have test : Measurable fun z : X × ℕ => Y z.2 z.1 := measurable_from_prod_countable_left m
  exact fun k => (test.comp ((D.borel k).prodMk mp)).setOf

namespace Choice
variable {D : Listing E} {Y : ℕ → X → Prop} (A : Choice D Y)

def point (x : X) := D.atIndex x (A.addr x)

def send (z : X × Seq) : X × Seq := (A.point z.1, z.2)

theorem measurable_point : Measurable A.point := by
  have test : Measurable fun z : X × ℕ => D.atIndex z.1 z.2 :=
    measurable_from_prod_countable_left D.borel
  exact test.comp (measurable_id.prodMk A.ma)

theorem measurable_send : Measurable A.send :=
  (A.measurable_point.comp measurable_fst).prodMk measurable_snd

/-- Related points land in the same restricted product class. -/
theorem related {a b : X × Seq} (e : (ProductRel E).r a b) :
    (ProductRel (restrict E (Y (A.piece a.1)))).r (A.send a) (A.send b) := by
  have hb : Y (A.piece a.1) (A.point b.1) := by
    rw [A.same e.1]
    exact A.hit _
  exact ⟨⟨E.trans (E.symm (D.related _ _)) (E.trans e.1 (D.related _ _)),
    Or.inr ⟨A.hit _, hb⟩⟩, e.2⟩

/-- Conversely, a relation between images implies an ambient relation. -/
theorem reflect {a b : X × Seq} {i : ℕ}
    (e : (ProductRel (restrict E (Y i))).r (A.send a) (A.send b)) :
    (ProductRel E).r a b :=
  ⟨E.trans (D.related _ _) (E.trans e.1.1 (E.symm (D.related _ _))), e.2⟩

/-- For a listing by group moves, each fixed address is injective. Thus
one active fiber has at most n points, as in §5. -/
theorem active_card (inj : ∀ i, Function.Injective (fun x => D.atIndex x i))
    (n : ℕ) (z : X × Seq) :
    {b | A.addr b.1 < n ∧ A.send b = z}.encard ≤ ↑n := by
  rw [← Set.Nat.encard_range n]
  refine Set.encard_le_encard_of_injOn (f := fun b => A.addr b.1) (fun _ h => h.1) ?_
  intro a ha b hb eq
  have e := ha.2.trans hb.2.symm
  have hp : D.atIndex a.1 (A.addr a.1) = D.atIndex b.1 (A.addr b.1) := congrArg Prod.fst e
  change A.addr a.1 = A.addr b.1 at eq
  rw [eq] at hp
  exact Prod.ext (inj _ hp) (Prod.mk.inj e).2

/-- An active fiber is covered by finitely many fibers of the listed maps.
No bound on those fiber sizes is required. -/
theorem active_finite (fib : ∀ i y, {x | D.atIndex x i = y}.Finite)
    (n : ℕ) (z : X × Seq) : {b | A.addr b.1 < n ∧ A.send b = z}.Finite := by
  have h := (finite_Iio n).biUnion
    (t := fun i => (fun x => (x, z.2)) '' {x | D.atIndex x i = z.1})
    (fun i _ => (fib i z.1).image _)
  refine h.subset ?_
  rintro b ⟨le, rfl⟩
  exact mem_iUnion₂.mpr ⟨A.addr b.1, le, b.1, rfl, rfl⟩

variable [StandardBorelSpace X]
variable (fib : ∀ i y, {x | D.atIndex x i = y}.Finite) (H : ℕ → Chain (X × Seq))

/-- At stage n use the assigned piece for the first n addresses, and singletons elsewhere. -/
def pull (n : ℕ) : Part (X × Seq) where
  r a b := a = b ∨ A.addr a.1 < n ∧ A.addr b.1 < n ∧ A.piece a.1 = A.piece b.1 ∧
    ((H (A.piece a.1)).stage n).r (A.send a) (A.send b)
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro a b (rfl | ⟨ha, hb, eq, r⟩)
      · exact Or.inl rfl
      refine Or.inr ⟨hb, ha, eq.symm, ?_⟩
      rw [← eq]
      exact ((H (A.piece a.1)).stage n).iseqv.symm r
    · rintro a b c (rfl | ⟨ha, hb, eq, r⟩) e
      · exact e
      rcases e with rfl | ⟨_, hc, eq', r'⟩
      · exact Or.inr ⟨ha, hb, eq, r⟩
      rw [← eq] at r'
      exact Or.inr ⟨ha, hc, eq.trans eq', ((H (A.piece a.1)).stage n).iseqv.trans r r'⟩
  test := by
    have active : Measurable fun a : X × Seq => A.addr a.1 < n :=
      (measurableSet_lt (A.ma.comp measurable_fst) measurable_const).mem
    have key : Measurable fun a : X × Seq => A.piece a.1 := A.mp.comp measurable_fst
    have test : Measurable fun p : ((X × Seq) × (X × Seq)) × ℕ =>
        ((H p.2).stage n).r p.1.1 p.1.2 :=
      measurable_from_prod_countable_left fun i => ((H i).stage n).test
    exact (measurable_fst.eq measurable_snd).or ((active.comp measurable_fst).and
      ((active.comp measurable_snd).and (((key.comp measurable_fst).eq (key.comp measurable_snd)).and
        (test.comp (((A.measurable_send.comp measurable_fst).prodMk
          (A.measurable_send.comp measurable_snd)).prodMk (key.comp measurable_fst))))))
  fin a := by
    have h := (((H (A.piece a.1)).stage n).fin (A.send a)).biUnion
      (t := fun z => {b | A.addr b.1 < n ∧ A.send b = z})
      (fun z _ => A.active_finite fib n z)
    refine ((finite_singleton a).union h).subset ?_
    rintro b (rfl | ⟨_, hb, _, r⟩)
    · exact Or.inl rfl
    · exact Or.inr (mem_iUnion₂.mpr ⟨A.send b, r, hb, rfl⟩)

def chain : Chain (X × Seq) where
  stage := A.pull fib H
  step := by
    rintro n a b (rfl | ⟨ha, hb, eq, r⟩)
    · exact Or.inl rfl
    exact Or.inr ⟨Nat.lt_succ_of_lt ha, Nat.lt_succ_of_lt hb, eq,
      (H _).step _ _ _ r⟩

end Choice
end Gluing

/-- §5, Corollary 3, final paragraph. Glue the product conclusions for a
countable Borel cover whose members need not be invariant. -/
theorem glue [StandardBorelSpace X] (D : Listing E)
    (fib : ∀ i y, {x | D.atIndex x i = y}.Finite)
    (Y : ℕ → X → Prop) (m : ∀ i, Measurable (Y i))
    (covers : ∀ x, ∃ i, Y i x)
    (pieces : ∀ i, ProductConclusion (restrict E (Y i))) : ProductConclusion E := by
  obtain ⟨A⟩ := Gluing.assign D Y m covers
  choose L mL onPiece compact using pieces
  choose H exhaust using fun i => (onPiece i).2
  let f (x : X) := L (A.piece x) (A.point x)
  have mf : Measurable f := by
    have joint : Measurable fun z : X × ℕ => L z.2 z.1 := measurable_from_prod_countable_left mL
    exact joint.comp (A.measurable_point.prodMk A.mp)
  obtain ⟨listing⟩ := product_listed D
  refine ⟨f, mf, ⟨listing.some (p := fun _ z => Beats z.2 (f z.1)) measurable_id
    (fun _ h => (measurable_beats f mf).comp h), A.chain fib H, ?_⟩,
    fun x => compact _ _⟩
  rintro a ⟨z, az, hit⟩ b
  have success : Sat (ProductRel (restrict E (Y (A.piece a.1))))
      (fun p => Beats p.2 (L (A.piece a.1) p.1)) (A.send a) := by
    refine ⟨A.send z, A.related az, ?_⟩
    rw [A.same az.1]
    exact hit
  have iff := exhaust _ _ success (A.send b)
  constructor
  · intro e
    obtain ⟨j, hj⟩ := iff.mp (A.related e)
    let n := max j (max (A.addr a.1) (A.addr b.1) + 1)
    have late : max (A.addr a.1) (A.addr b.1) < n :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    exact ⟨n, Or.inr ⟨lt_of_le_of_lt (le_max_left _ _) late,
      lt_of_le_of_lt (le_max_right _ _) late, A.same e.1, (H _).later (le_max_left _ _) hj⟩⟩
  · rintro ⟨n, rfl | ⟨_, _, _, h⟩⟩
    · exact (ProductRel E).refl _
    · exact A.reflect (iff.mpr ⟨n, h⟩)

end OccasionalBounds
