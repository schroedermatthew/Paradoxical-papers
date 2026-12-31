import ExceptionalSets.Waiting

/-! # §5. Increasing Borel graphs with finite connected components -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime]
local instance graphsMeasurable : MeasurableSpace ℤ_[p] := borel _
local instance graphsBorel : BorelSpace ℤ_[p] := ⟨rfl⟩

/-- No symmetry convention is required. An edge in either direction counts,
and connected components use the equivalence closure. -/
structure Graphs (T : Pair p) (X : Set ℤ_[p]) where
  domain : MeasurableSet X
  large : X ∈ residual ℤ_[p]
  inv : ∀ b (x : X), T b x ∈ X
  edge : ℕ → X → X → Prop
  finite : ∀ n x, {y | Relation.EqvGen (edge n) x y}.Finite
  borelGraph : ∀ n, Measurable fun z : X × X => edge n z.1 z.2
  inc : ∀ {n m}, n ≤ m → ∀ x y, edge n x y → edge m x y
  hit : ∀ b (x : X), ∃ n, edge n x ⟨T b x,inv b x⟩ ∨ edge n ⟨T b x,inv b x⟩ x

namespace Graphs
variable {T : Pair p} {X : Set ℤ_[p]} (G : Graphs T X)

def joined (n : ℕ) (x : X) := ∀ b,
  G.edge n x ⟨T b x,G.inv b x⟩ ∨ G.edge n ⟨T b x,G.inv b x⟩ x

theorem exists_bound (x : X) : ∃ n, G.joined n x := by
  choose k hk using fun b => G.hit b x
  refine ⟨max (k true) (k false),fun b => ?_⟩
  have e : k b ≤ max (k true) (k false) := by cases b <;> simp
  exact (hk b).imp (G.inc e _ _) (G.inc e _ _)

def wait (x : X) := Nat.find (G.exists_bound x)

theorem wait_le (n : ℕ) (x : X) : G.wait x ≤ n ↔ G.joined n x := by
  refine ⟨fun h b => ?_,Nat.find_min' (G.exists_bound x)⟩
  exact (Nat.find_spec (G.exists_bound x) b).imp (G.inc h _ _) (G.inc h _ _)

theorem measurable_joined (n : ℕ) : Measurable (G.joined n) := by
  apply Measurable.forall
  intro b
  have f : Measurable fun x : X => (⟨T b x,G.inv b x⟩ : X) :=
    (((T b).continuous.measurable.comp measurable_subtypeVal).subtype_mk)
  exact ((G.borelGraph n).comp (measurable_id.prodMk f)).or
    ((G.borelGraph n).comp (f.prodMk measurable_id))

theorem measurable_wait : Measurable G.wait :=
  measurable_find G.exists_bound fun n => (G.measurable_joined n).setOf

def W (n : ℕ) := Subtype.val '' {x : X | G.wait x ≤ n}
def F := exceptional G.W

theorem increasing : Monotone G.W :=
  fun _ _ e => image_mono (fun _ h => le_trans h e)

theorem component_edge {m : ℕ} {x y : X} (ok : G.wait x ≤ m) (b : Bool)
    (e : y.val = T b x) : Relation.EqvGen (G.edge m) x y := by
  have a : y = (⟨T b x,G.inv b x⟩ : X) := Subtype.ext e
  rw [a]
  rcases (G.wait_le _ _).mp ok b with h|h
  · exact .rel _ _ h
  · exact .symm _ _ (.rel _ _ h)

theorem blocks : Blocks T G.F := by
  intro s _ w δ ret x
  by_contra miss
  have avoid (y) (hy : y ∈ w.trace s x) : y ∉ G.F := fun e => miss ⟨y,e,hy⟩
  obtain ⟨m,ev⟩ := uniform G.increasing (w.compact s x) avoid
  let f (a : ℕ × ℕ) := (Homeomorph.addRight (a.1 • δ)).trans (w.atTime a.2)
  obtain ⟨y,hy,free⟩ := avoid_all (ball_open s x) ⟨x,rfl⟩ ev f
  have good (n i : ℕ) (hi : i ≤ w.len) : w.atTime i (y + n • δ) ∈ G.W m := by
    apply free (n,i)
    apply w.in_trace _ hi
    change PadicInt.toZModPow s (y + n • δ) = _
    rw [map_add,map_nsmul,ret.2.1,smul_zero,add_zero]
    exact hy
  unfold W at good
  choose z ok link using good
  have start (n : ℕ) : (z n 0 (Nat.zero_le _)).val = y+n • δ := by rw [link,w.start]
  have path (n i : ℕ) (hi : i ≤ w.len) :
      Relation.EqvGen (G.edge m) (z n 0 (Nat.zero_le _)) (z n i hi) := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      have lt : i < w.len := hi
      refine .trans _ _ _ (ih lt.le) ?_
      obtain ⟨b,e|e⟩ := w.step i lt
      · exact G.component_edge (ok n i lt.le) b (by rw [link,link,e])
      · exact .symm _ _ (G.component_edge (ok n _ hi) b (by rw [link,link,e]))
  have all (n : ℕ) :
      Relation.EqvGen (G.edge m) (z 0 0 (Nat.zero_le _)) (z n 0 (Nat.zero_le _)) := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      have e : z (n+1) 0 (Nat.zero_le _) = z n w.len le_rfl := by
        apply Subtype.ext
        rw [start,link,ret.2.2,succ_nsmul,← add_assoc]
      rw [e]
      exact .trans _ _ _ ih (path n _ le_rfl)
  have inj : Function.Injective (fun n => z n 0 (Nat.zero_le _)) := by
    intro i j h
    have a : y + i • δ = y + j • δ := (start i).symm.trans ((congrArg Subtype.val h).trans (start j))
    have e : (i : ℤ_[p]) * δ = (j : ℤ_[p]) * δ := by
      simpa only [nsmul_eq_mul] using add_left_cancel a
    exact Nat.cast_injective (R := ℤ_[p]) (mul_right_cancel₀ ret.1 e)
  exact (Set.infinite_range_of_injective inj)
    ((G.finite m (z 0 0 (Nat.zero_le _))).subset (by rintro _ ⟨n,rfl⟩; exact all n))

theorem lemma2 : IsClosed G.F ∧ IsNowhereDense G.F ∧ Blocks T G.F := by
  have good (n) : BaireMeasurableSet (G.W n) :=
    (G.domain.subtype_image
      (((measurable_of_countable (fun i => i ≤ n)).comp G.measurable_wait).setOf)).baireMeasurableSet
  have cover : ∀ᶠ x in residual ℤ_[p], ∃ n, x ∈ G.W n := by
    filter_upwards [G.large] with x hx
    exact ⟨G.wait ⟨x,hx⟩,⟨x,hx⟩,le_refl (G.wait ⟨x,hx⟩),rfl⟩
  exact ⟨(category good cover).1,(category good cover).2,G.blocks⟩

#print axioms measurable_wait
#print axioms lemma2
end Graphs
end ExceptionalSets
