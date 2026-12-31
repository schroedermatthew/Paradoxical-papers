import ExceptionalSets.Affine

/-! # §§1–2. Waiting times on a comeager Borel domain -/

open Set Filter Topology
open scoped Classical
noncomputable section
namespace ExceptionalSets

variable {p : ℕ} [hp : Fact p.Prime]
local instance : MeasurableSpace ℤ_[p] := borel _
local instance : BorelSpace ℤ_[p] := ⟨rfl⟩

/-- The part of the exhaustion needed for the first conclusion of Theorem 1.
Only the inclusion of each generating edge in the union is used. -/
structure Exhaustion (T : Pair p) (X : Set ℤ_[p]) where
  domain : MeasurableSet X
  large : X ∈ residual ℤ_[p]
  inv : ∀ b (x : X), T b x ∈ X
  H : ℕ → Setoid X
  finite : ∀ n x, {y | (H n).r x y}.Finite
  borelGraph : ∀ n, Measurable fun z : X × X => (H n).r z.1 z.2
  inc : ∀ {n m}, n ≤ m → ∀ x y, (H n).r x y → (H m).r x y
  hit : ∀ b (x : X), ∃ n, (H n).r x ⟨T b x,inv b x⟩

namespace Exhaustion
variable {T : Pair p} {X : Set ℤ_[p]} (H : Exhaustion T X)

def joined (n : ℕ) (x : X) := ∀ b, (H.H n).r x ⟨T b x,H.inv b x⟩

theorem exists_bound (x : X) : ∃ n, H.joined n x := by
  choose k hk using fun b => H.hit b x
  exact ⟨max (k true) (k false),fun b => H.inc
    (show k b ≤ _ by cases b <;> simp) _ _ (hk b)⟩

def wait (x : X) := Nat.find (H.exists_bound x)

theorem measurable_joined (n) : Measurable (H.joined n) := by
  apply Measurable.forall
  intro b
  exact (H.borelGraph n).comp (measurable_id.prodMk
    (((T b).continuous.measurable.comp measurable_subtypeVal).subtype_mk))

theorem measurable_wait : Measurable H.wait :=
  measurable_find H.exists_bound fun n => (H.measurable_joined n).setOf

theorem wait_le (x : X) (n : ℕ) : H.wait x ≤ n ↔ H.joined n x :=
  ⟨fun h b => H.inc h _ _ (Nat.find_spec (H.exists_bound x) b),fun e => Nat.find_min' (H.exists_bound x) e⟩

def extension (n : ℕ) : Setoid ℤ_[p] where
  r x y := x = y ∨ ∃ (hx : x ∈ X) (hy : y ∈ X), (H.H n).r ⟨x,hx⟩ ⟨y,hy⟩
  iseqv := by
    refine ⟨fun _ => .inl rfl,?_,?_⟩
    · rintro x y (rfl|⟨hx,hy,e⟩)
      · exact .inl rfl
      · exact .inr ⟨hy,hx,(H.H n).symm e⟩
    · rintro x y z (rfl|⟨hx,hy,e⟩) k
      · exact k
      rcases k with rfl|⟨_,hz,d⟩
      · exact .inr ⟨hx,hy,e⟩
      · exact .inr ⟨hx,hz,(H.H n).trans e d⟩

theorem extended_iff (x : X) (n : ℕ) :
    (∀ b, (H.extension n).r x (T b x)) ↔ H.wait x ≤ n := by
  rw [H.wait_le]
  constructor
  · intro h b
    rcases h b with e|⟨_,_,e⟩
    · have a : x = (⟨T b x,H.inv b x⟩ : X) := Subtype.ext e
      exact a ▸ (H.H n).refl _
    · exact e
  · exact fun h b => .inr ⟨x.prop,H.inv b x,h b⟩

def stages : Stages T where
  H := H.extension
  inc := by
    rintro i j le x y (e|⟨hx,hy,e⟩)
    · exact .inl e
    · exact .inr ⟨hx,hy,H.inc le _ _ e⟩
  finite n x := by
    by_cases hx : x ∈ X
    · apply ((H.finite n ⟨x,hx⟩).image Subtype.val).subset
      rintro y (rfl|⟨_,hy,e⟩)
      · exact ⟨⟨x,hx⟩,(H.H n).refl _,rfl⟩
      · exact ⟨⟨y,hy⟩,e,rfl⟩
    · apply (finite_singleton x).subset
      rintro y (rfl|⟨h,_,_⟩)
      · exact rfl
      · contradiction
  good n := by
    have e : {x | ∀ b, (H.extension n).r x (T b x)} =
        Subtype.val '' {x | H.wait x ≤ n} ∪ {x | ∀ b, x = T b x} := by
      ext x
      constructor
      · intro h
        by_cases hx : x ∈ X
        · exact .inl ⟨⟨x,hx⟩,(H.extended_iff _ _).mp h,rfl⟩
        exact .inr (fun b => (h b).resolve_right fun a => hx a.choose)
      · rintro (⟨z,hz,rfl⟩|h)
        · exact (H.extended_iff _ _).mpr hz
        · exact fun b => .inl (h b)
    rw [e]
    apply MeasurableSet.baireMeasurableSet
    exact (H.domain.subtype_image ((measurable_of_countable (fun i => i ≤ n)).comp H.measurable_wait).setOf).union
      (Measurable.forall fun b => measurable_id.eq (T b).continuous.measurable).setOf
  cover := by
    filter_upwards [H.large] with x hx
    exact ⟨H.wait ⟨x,hx⟩,(H.extended_iff ⟨x,hx⟩ _).mpr le_rfl⟩

/-- The ambient neighborhood definition and the residue-ball test coincide. -/
theorem exceptional_iff (x : ℤ_[p]) : x ∈ H.stages.F ↔
    ∀ s m : ℕ, ¬ IsMeagre (Subtype.val '' {y : X | y.val ∈ ball s x ∧ m < H.wait y}) := by
  constructor
  · intro h s m tiny
    apply h
    refine ⟨ball s x,ball_open _ _,rfl,m,?_⟩
    filter_upwards [H.large,tiny] with y hy avoid inside
    apply (H.extended_iff ⟨y,hy⟩ m).mpr
    exact le_of_not_gt (fun late => avoid ⟨⟨y,hy⟩,⟨inside,late⟩,rfl⟩)
  · rintro h ⟨U,op,hx,m,g⟩
    obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
    obtain ⟨s,small⟩ := PadicInt.exists_pow_neg_lt p pos
    apply h s m
    unfold IsMeagre
    filter_upwards [g] with y good
    rintro ⟨z,⟨hz,late⟩,rfl⟩
    rw [ball_closed,Metric.mem_closedBall] at hz
    exact late.not_ge ((H.extended_iff z m).mp (good (sub (Metric.mem_ball.mpr (hz.trans_lt small)))))

end Exhaustion
end ExceptionalSets
