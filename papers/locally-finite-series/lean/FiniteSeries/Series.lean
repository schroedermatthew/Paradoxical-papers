import FiniteSeries.Factor
import FiniteSeries.Abelian

/-! # §2.3. Limit terms, Lemma 3 and the conclusions of Theorem 2 -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

open Paint

variable {Q : Type} [Group Q] {π : G →* Q}
variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [OrderTop ι] [WellFoundedLT ι]

/-- An ordinal interval can be used directly as the index type.
At a nonzero limit, the reverse inclusion follows from monotonicity. -/
structure Series (π : G →* Q) (L : ι → Subgroup G) : Prop where
  start : L ⊥ = ⊥
  finish : L ⊤ = π.ker
  mono : Monotone L
  norm : ∀ i, (L i).Normal
  union : ∀ i, ⊥ < i → (¬ ∃ j, j ⋖ i) → ∀ g ∈ L i, ∃ j < i, g ∈ L j

variable {L : ι → Subgroup G}

omit [WellFoundedLT ι] in
theorem Series.le (s : Series π L) (i) : L i ≤ π.ker := s.finish ▸ s.mono (le_top (a := i))

omit [WellFoundedLT ι] in
/-- A single lower term contains the finitely many errors which
decide the width comparisons at a limit. -/
theorem Series.earlier (s : Series π L) (i) (hi : ⊥ < i) (lim : ¬ ∃ j, j ⋖ i)
    (U : Finset G) (u : ∀ a ∈ U, a ∈ L i) : ∃ j < i, ∀ a ∈ U, a ∈ L j := by
  choose j hj h using fun a : ↥U => s.union i hi lim _ (u _ a.property)
  refine ⟨Finset.univ.sup j, (Finset.sup_lt_iff hi).mpr (fun a _ => hj a),?_⟩
  intro a ha
  exact s.mono (Finset.le_sup (f := j) (Finset.mem_univ ⟨a,ha⟩)) (h ⟨a,ha⟩)

variable [MeasurableConstSMul G X]

/-- Lemma 3 for a finite list of moves stable modulo KN, using the
size of the supplied representative list in place of the index sum. -/
theorem lift_series {Ω : (X → ℕ) → Prop} (reg : Preserved G Ω) (loc : LocallyFinite π) (s : Series π L)
    (slow : ∀ i j, i ⋖ j → Slow (L i) (L j)) (R : Subgroup G)
    (T : Finset G) (base : AtTerm π R ⊥ T X Ω) (i : ι) :
    AtTerm π R (L i) T X Ω := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases e : i = ⊥
    · rw [e,s.start]
      exact base
    by_cases j : ∃ j, j ⋖ i
    · obtain ⟨j,hj⟩ := j
      have := s.norm j
      exact successor reg loc (s.le _) (slow j i hj) (ih j hj.1)
    intro K f k l W v w
    obtain ⟨U,h,_,err⟩ := errors_of_width f w k v
    obtain ⟨a,ha,u⟩ := s.earlier i (bot_lt_iff_ne_bot.mpr e) j U h
    apply ih a ha K f k l W v
    refine ⟨w.1,?_⟩
    intro t ht b hb
    obtain ⟨r,hr,q,hq,h⟩ := err t ht b hb
    exact ⟨r,hr,q,hq,u _ h⟩

variable [StandardBorelSpace X]

/-- The Borel specialization of the series induction. -/
theorem lemma3 (loc : LocallyFinite π) (s : Series π L)
    (slow : ∀ i j, i ⋖ j → Slow (L i) (L j)) (R : Subgroup G)
    (T : Finset G) (sym : ∀ t ∈ T, t⁻¹ ∈ T) (i : ι) :
    AtTerm π R (L i) T X (fun _ => True) :=
  lift_series (fun _ _ _ _ _ => trivial) loc s slow R T (Paint.start sym) i

/-- At the last term W=T suffices for every K. The count is
F(1+|T|), fixed before K. -/
theorem Series.uniform (s : Series π L) (loc : LocallyFinite π)
    (slow : ∀ i j, i ⋖ j → Slow (L i) (L j)) (D : Balls G) : D.Uniform π X := by
  obtain ⟨R,r⟩ := interior D
  intro k
  refine ⟨F ((D.B k).card+1),?_⟩
  intro K f i h
  have a := lemma3 (X := X) loc s slow R (D.B k) (fun _ m => D.inv m) ⊤
  rw [s.finish] at a
  have w : Width K π.ker (D.B k) (D.B k) := by
    refine ⟨Finset.Subset.refl _,fun t ht b hb => ⟨_,ht,1,K.one_mem,?_⟩⟩
    simpa only [inv_one,mul_one] using Subgroup.Normal.conj_mem _ (h hb) t
  obtain ⟨c,H,d,b,hf,hr,hh⟩ := a K f (fun g hg => (r g).mpr (i g hg)) h _ (fun g hg =>
    (r g).mpr ⟨k,hg⟩) w
  exact ⟨c,H,fun j => d.1.eq measurable_const,b,d.2.1,hf,fun g hg => (r g).mp (hr hg),
    hh,d.2.2.1⟩

/-- The quantitative conclusion needs only the given polynomial
growth estimate for this alphabet. -/
theorem theorem2_partition (loc : LocallyFinite π) (s : Series π L)
    (slow : ∀ i j, i ⋖ j → Slow (L i) (L j)) (S : Alphabet G)
    (b : ℕ) (p : S.words.Polynomial π b) :
    S.words.Overlap X (5^(b+1)) :=
  Balls.partition_of_uniform (fun a f h _ => loc a f h) (s.uniform loc slow _) p

/-- Theorem 2 with local polynomial growth as the §3.1 input.
Both conclusions now use the normal series, with no assumed coloring. -/
theorem theorem2 [Countable G] (loc : LocallyFinite π) (s : Series π L)
    (slow : ∀ i j, i ⋖ j → Slow (L i) (L j))
    (poly : ∀ S : Alphabet G, ∃ b : ℕ, S.words.Polynomial π b) :
    Hyperfinite G X ∧ ∀ (S : Alphabet G) (b : ℕ), S.words.Polynomial π b →
      S.words.Overlap X (5^(b+1)) :=
  theorem2_of_uniform π loc (fun _ => s.uniform loc slow _) poly

/-- No separate growth input remains when the projection is abelian. -/
theorem theorem2_abelian [Countable G] {P : Type} [CommGroup P] {ρ : G →* P}
    (loc : LocallyFinite ρ) (s : Series ρ L)
    (slow : ∀ i j, i ⋖ j → Slow (L i) (L j)) :
    Hyperfinite G X :=
  (theorem2 loc s slow (fun S => ⟨_,S.abelian ρ⟩)).1

end FiniteSeries
