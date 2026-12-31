import LampDimension.Color
import LampDimension.Boxes
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Pi

/-! # §6.3. Qualitative clock input from the project's earlier Corollary 2

This argument supplies clocks at arbitrary accuracy. It gives no claim about
the quantitative list size or simultaneous diameter in Theorem A. -/

set_option autoImplicit false

/-! Counting labels with multiplicity, including for actions with stabilizers. -/
namespace MajorityClock

open Finset

abbrev Token (n k : ℕ) := Fin n ×ₗ Fin k

variable {G : Type} {X : Type*} {n k : ℕ}

def multiplicity (Q : Finset G) (f : Q → Fin n) (z : Fin n) : ℕ :=
  (univ.filter (fun a : Q => f a = z)).card

def tokens (k : ℕ) (Q : Finset G) (f : Q → Fin n) : Finset (Token n k) :=
  univ.biUnion fun z : Fin n =>
    (univ.filter fun j : Fin k => j.val < multiplicity Q f z).image
      (fun j => toLex (z, j))

theorem mem_tokens {Q : Finset G} {f : Q → Fin n} {a : Token n k} :
    a ∈ tokens k Q f ↔ (ofLex a).2.val < multiplicity Q f (ofLex a).1 := by
  rw [tokens, mem_biUnion]
  constructor
  · rintro ⟨z, _, ha⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hj).2
  · intro h
    exact ⟨(ofLex a).1, mem_univ _, mem_image.mpr
      ⟨(ofLex a).2, mem_filter.mpr ⟨mem_univ _, h⟩, by simp⟩⟩

theorem card_tokens (Q : Finset G) (f : Q → Fin n) (hk : Q.card < k) :
    (tokens k Q f).card = Q.card := by
  unfold tokens
  rw [card_biUnion]
  · trans ∑ z : Fin n, multiplicity Q f z
    · refine sum_congr rfl fun z _ => ?_
      rw [card_image_of_injective _ (by
        intro i j hij
        exact (congrArg Prod.snd (toLex.injective hij)))]
      have bound : multiplicity Q f z < k := by
        unfold multiplicity
        exact lt_of_le_of_lt (card_filter_le _ _) (by simpa using hk)
      let b : Fin k := ⟨multiplicity Q f z, bound⟩
      have eq : (univ.filter fun j : Fin k => j.val < multiplicity Q f z) = Iio b := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_Iio]
        rfl
      rw [eq, Fin.card_Iio]
    · unfold multiplicity
      rw [sum_card_fiberwise_eq_card_filter]
      simp
  · intro z _ w _ ne
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, he⟩ := mem_image.mp hv
    exact ne (congrArg Prod.fst (toLex.injective he.symm))

theorem tokens_mono {Q R : Finset G} {f : Q → Fin n} {g : R → Fin n}
    (e : Q → R) (inj : Function.Injective e) (agree : ∀ a, f a = g (e a)) :
    tokens k Q f ⊆ tokens k R g := by
  intro a ha
  apply mem_tokens.mpr
  refine lt_of_lt_of_le (mem_tokens.mp ha) ?_
  unfold multiplicity
  refine card_le_card_of_injOn e ?_ inj.injOn
  intro b hb
  exact mem_filter.mpr ⟨mem_univ _, (agree b).symm.trans (mem_filter.mp hb).2⟩

/-- A deterministic choice of an address from a finite pattern. Its color
is the color of every least token under the given permutation. -/
theorem chooseAddress (Q : Finset G) (hq : Q.Nonempty) (hk : Q.card < k)
    (π : Equiv.Perm (Token n k)) :
    ∃ pick : (Q → Fin n) → Q, ∀ f a, a ∈ tokens k Q f →
      (∀ b ∈ tokens k Q f, π a ≤ π b) → f (pick f) = (ofLex a).1 := by
  classical
  refine Classical.axiomOfChoice (β := fun _ : Q → Fin n => ↥Q)
    (r := fun f u => ∀ a ∈ tokens k Q f, (∀ b ∈ tokens k Q f, π a ≤ π b) →
      f u = (ofLex a).1) ?_
  intro f
  have hpos : (tokens k Q f).Nonempty := by
    rw [← card_pos, card_tokens Q f hk]
    exact hq.card_pos
  obtain ⟨b, hb, low⟩ := exists_min_image _ π hpos
  have hmass : 0 < multiplicity Q f (ofLex b).1 :=
    lt_of_le_of_lt (Nat.zero_le _) (mem_tokens.mp hb)
  obtain ⟨u, hu⟩ := card_pos.mp hmass
  refine ⟨u, fun a ha h => ?_⟩
  have he : a = b := π.injective (le_antisymm (h _ hb) (low _ ha))
  rw [he]
  exact (mem_filter.mp hu).2

variable [Group G] [MulAction G X]

def patternOf (c : X → Fin n) (Q : Finset G) (x : X) : Q → Fin n :=
  fun a => c (a.val • x)

theorem commonWindow (c : X → Fin n) (x : X) (L Q U : Finset G) (g : G)
    (inside : ∀ a ∈ L, a * g⁻¹ ∈ Q) (outside : ∀ a ∈ Q, a * g ∈ U) :
    tokens k L (patternOf c L x) ⊆ tokens k Q (patternOf c Q (g • x)) ∧
    tokens k Q (patternOf c Q (g • x)) ⊆ tokens k U (patternOf c U x) := by
  constructor
  · apply tokens_mono (fun a => ⟨a.val * g⁻¹, inside _ a.property⟩)
    · intro a b h
      exact Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
    · intro a
      simp [patternOf, mul_smul]
  · apply tokens_mono (fun a => ⟨a.val * g, outside _ a.property⟩)
    · intro a b h
      exact Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
    · intro a
      simp [patternOf, mul_smul]

/-- Turn the chosen address into a nonnegative bounded reading.
The sign is negative because the addresses act on the left. -/
def radius (χ : G → ℤ) (Q : Finset G) : ℕ := ∑ a ∈ Q, (χ a).natAbs

omit [Group G] in
theorem addressBound (χ : G → ℤ) (Q : Finset G) (a : Q) :
    (χ a.val).natAbs ≤ radius χ Q :=
  single_le_sum (f := fun g => (χ g).natAbs) (fun _ _ => Nat.zero_le _) a.property

def readAddress (χ : G → ℤ) (Q : Finset G) (a : Q) :
    Fin (2 * radius χ Q + 1) :=
  ⟨((radius χ Q : ℤ) - χ a.val).toNat, by
    have := addressBound χ Q a
    omega⟩

omit [Group G] in
theorem readAddress_eq (χ : G → ℤ) (Q : Finset G) (a : Q) :
    ((readAddress χ Q a).val : ℤ) = (radius χ Q : ℤ) - χ a.val := by
  have := addressBound χ Q a
  unfold readAddress
  simp only
  omega

theorem sameAnchor (χ : G → ℤ) (mul : ∀ a b, χ (a*b) = χ a + χ b)
    (stab : ∀ (x : X) (g : G), g • x = x → χ g = 0)
    (x : X) (g a b : G) (h : a • x = (b * g) • x) :
    χ a = χ b + χ g := by
  have hs := stab x (a⁻¹ * (b*g)) (by rw [mul_smul, ← h, inv_smul_smul])
  have hc := stab x (a⁻¹ * a) (by rw [inv_mul_cancel, one_smul])
  rw [mul, mul] at hs
  rw [mul] at hc
  omega

variable [MeasurableSpace X] [MeasurableConstSMul G X]

/-- The address is selected by a table on a finite space of color patterns. -/
theorem readingMeasurable (χ : G → ℤ) (Q : Finset G) (c : X → Fin n)
    (hc : Measurable c) (pick : (Q → Fin n) → Q) :
    Measurable (fun x => readAddress χ Q (pick (patternOf c Q x))) := by
  have hm : Measurable (patternOf c Q) :=
    measurable_pi_iff.mpr fun a => hc.comp (measurable_const_smul a.val)
  exact (measurable_of_finite (fun f => readAddress χ Q (pick f))).comp hm

variable [StandardBorelSpace X]

/-- Finite-set form. The index set and all functions are chosen before x.
The *same* subfamily at x works for all the moves in T. -/
theorem majorityOnFinite (χ : G → ℤ) (mul : ∀ a b, χ (a*b) = χ a + χ b)
    (t : G) (ht : χ t = 1) (comm : ∀ a b, χ a = 0 → χ b = 0 → a*b = b*a)
    (stab : ∀ (x : X) (g : G), g • x = x → χ g = 0)
    (T : Finset G) (one : 1 ∈ T) (ε : ℝ) (he : 0 < ε) :
    ∃ M H : ℕ, 0 < M ∧ ∃ p : Fin M → X → Fin (H + 1),
      (∀ i, Measurable (p i)) ∧ ∀ x, ∃ I : Finset (Fin M),
        (1 - ε) * (M : ℝ) ≤ (I.card : ℝ) ∧
        ∀ i ∈ I, ∀ g ∈ T, ((p i (g • x)).val : ℤ) = (p i x).val + χ g := by
  obtain ⟨L,Q,U,hL,ratio,hT⟩ := boxes χ mul t ht comm T ε he
  have lq : L ⊆ Q := fun a ha => by simpa using (hT 1 one).1 a ha
  have qu : Q ⊆ U := fun a ha => by simpa using (hT 1 one).2 a ha
  have qpos := hL.mono lq
  have upos := qpos.mono qu
  obtain ⟨n, c, hc, sep⟩ := finiteColor (X := X) U
  let k := U.card + 1
  have ku : U.card < k := Nat.lt_succ_self _
  have kq : Q.card < k := lt_of_le_of_lt (card_le_card qu) ku
  have kl : L.card < k := lt_of_le_of_lt (card_le_card lq) kq
  let P := Equiv.Perm (Token n k)
  let e := Fintype.equivFin P
  choose pick hpick using (fun π : P => chooseAddress Q qpos kq π)
  let p (i : Fin (Fintype.card P)) (x : X) :=
    readAddress χ Q (pick (e.symm i) (patternOf c Q x))
  refine ⟨Fintype.card P, 2 * radius χ Q, Fintype.card_pos, p,
    fun i => readingMeasurable χ Q c hc (pick (e.symm i)), ?_⟩
  intro x
  -- One common inner and outer set of tokens bounds all translated windows.
  let A := tokens k L (patternOf c L x)
  let B := tokens k U (patternOf c U x)
  have sub (g : G) (hg : g ∈ T) :
      A ⊆ tokens k Q (patternOf c Q (g • x)) ∧
      tokens k Q (patternOf c Q (g • x)) ⊆ B :=
    commonWindow c x L Q U g (hT g hg).1 (hT g hg).2
  have aCard : A.card = L.card := card_tokens _ _ kl
  have bCard : B.card = U.card := card_tokens _ _ ku
  have incl : A ⊆ B := (sub 1 one).1.trans (sub 1 one).2
  have bn : B.Nonempty := card_pos.mp (bCard.symm ▸ upos.card_pos)
  obtain ⟨S,size,good⟩ := goodOrders A B incl bn ε (by rwa [aCard, bCard])
  refine ⟨S.map e.toEmbedding, by rw [card_map]; exact size, ?_⟩
  intro i hi
  obtain ⟨π,hπ,rfl⟩ := mem_map.mp hi
  obtain ⟨a,ha,hmin⟩ := good π hπ
  let addr (y : X) := pick π (patternOf c Q y)
  have color (g : G) (hg : g ∈ T) :
      c ((addr (g • x)).val • (g • x)) = (ofLex a).1 :=
    hpick π _ a ((sub g hg).1 ha) (fun b hb => hmin b ((sub g hg).2 hb))
  have colx := color 1 one
  rw [one_smul] at colx
  intro g hg
  have coly := color g hg
  rw [← mul_smul] at coly
  have eq := sep x _ (qu (addr x).property) _ ((hT g hg).2 _ (addr (g • x)).property)
    (colx.trans coly.symm)
  have height := sameAnchor χ mul stab x g _ _ eq
  change ((readAddress χ Q (pick (e.symm (e π)) (patternOf c Q (g • x)))).val : ℤ) =
    (readAddress χ Q (pick (e.symm (e π)) (patternOf c Q x))).val + χ g
  rw [e.symm_apply_apply, readAddress_eq, readAddress_eq]
  change (radius χ Q : ℤ) - χ (addr (g • x)).val =
    (radius χ Q : ℤ) - χ (addr x).val + χ g
  omega

end MajorityClock

namespace MajorityClock

/-- An element has word length at most s exactly when it has a word of this
length or shorter in the two generators and their inverses. -/
def ShortWord {G : Type} [Group G] (a t : G) (s : ℕ) (g : G) : Prop :=
  ∃ w : List G, w.length ≤ s ∧ (∀ u ∈ w, u = a ∨ u = a⁻¹ ∨ u = t ∨ u = t⁻¹) ∧ w.prod = g

theorem finiteWindow {G : Type} [Group G] (a t : G) (s : ℕ) :
    ∃ T : Finset G, 1 ∈ T ∧ ∀ g, ShortWord a t s g → g ∈ T := by
  classical
  induction s with
  | zero =>
    refine ⟨{1}, by simp, ?_⟩
    rintro g ⟨w, hw, _, rfl⟩
    have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    simp [this]
  | succ s ih =>
    obtain ⟨T, _, hT⟩ := ih
    let letters : Finset G := {a, a⁻¹, t, t⁻¹}
    let step : G × G → G := fun z => z.1 * z.2
    refine ⟨insert 1 ((letters ×ˢ T).image step), by simp, ?_⟩
    rintro g ⟨w, hw, allowed, rfl⟩
    cases w with
    | nil => simp
    | cons u w =>
      have hu : u ∈ letters := by simpa [letters] using allowed u (by simp)
      have hprod := hT w.prod ⟨w, Nat.le_of_succ_le_succ hw,
        fun v hv => allowed v (List.mem_cons_of_mem _ hv), rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(u, w.prod), Finset.mem_product.mpr ⟨hu, hprod⟩, rfl⟩)

end MajorityClock
