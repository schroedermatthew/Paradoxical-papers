import OccasionalBounds.Geometry
import OccasionalBounds.Overlap

/-! # §§2–3. Bounded diameter partitions and the radius selected by the past -/

noncomputable section
open Set Filter
open scoped Classical
namespace OccasionalBounds
variable {X : Type} [MeasurableSpace X] {E : Setoid X} {n : ℕ}

/-- The family indexed by r tests radius r+1. The same positive q works at every radius. -/
def BallCondition (B : Geometry E) : Prop :=
  ∃ P : ℕ → ℕ → Part X, (∀ r t x y, (P r t).r x y → E.r x y) ∧
    (∀ r t, ∃ d, ∀ x y, (P r t).r x y → y ∈ B.W d x) ∧
    ∀ x, ∃ q : ℕ, 0 < q ∧ ∀ r, ∀ᶠ t in atTop, Few (P r t) q (B.W (r+1) x)

namespace Geometry
variable (B : Geometry E)

/-- Projection diameter bounded in terms of the starting prefix alone. -/
def controlled (n : ℕ) (S : Stage E n) :=
  ∀ v : Seq, ∃ d, ∀ a b : X × Seq, (∀ i < n, a.2 i = v i) →
    S.F.r a b → b.1 ∈ B.W d a.1

/-- The least upper bound over the entire prefix class is common and
unchanged by replacing the future. -/
theorem diameter {S : Stage E n} (h : B.controlled n S) :
    ∃ M : Seq → ℕ, (∀ v w, J n v w → M v = M w) ∧
      (∀ v w : Seq, (∀ i < n, v i = w i) → M v = M w) ∧
      ∀ v (a b : X × Seq), J n v a.2 → S.F.r a b → b.1 ∈ B.W (M v) a.1 := by
  choose d hd using h
  let front (v : Seq) := paste n v (fun _ => 0)
  have ex (v : Seq) : ∃ k, ∀ w, J n (front v) w → d w ≤ k := by
    obtain ⟨k,hk⟩ := ((J.finite n (front v)).image d).bddAbove
    exact ⟨k,fun w hw => hk ⟨w,hw,rfl⟩⟩
  let M v := Nat.find (ex v)
  have le (v w : Seq) (e : J n (front v) (front w)) : M v ≤ M w :=
    Nat.find_min' (ex v) fun a ha => Nat.find_spec (ex w) a (e.symm.trans ha)
  have same (v w : Seq) (e : J n (front v) (front w)) : M v = M w :=
    le_antisymm (le v w e) (le w v e.symm)
  refine ⟨M,fun v w e => same v w (e.cut n _),?_,?_⟩
  · intro v w e
    apply same
    intro i
    left
    by_cases a : i < n
    · simp [front,paste,a,e i a]
    · simp [front,paste,a]
  · intro v a b rel hb
    apply B.mono (Nat.find_spec (ex v) (front a.2) (rel.cut n _))
    exact hd _ _ _ (fun i hi => by simp [front,paste,hi]) hb

end Geometry

theorem ball_product [StandardBorelSpace X] (D : Listing E) (B : Geometry E)
    (h : BallCondition B) : ProductConclusion E := by
  obtain ⟨P,sub,diam,cover⟩ := h
  choose d hd using diam
  obtain ⟨q,mq,bound⟩ := bound_overlap D B.positive P cover
  suffices Nonempty (Method E) from this.some.product D
  refine ⟨⟨B.positive,q,mq,B.controlled,?_,?_⟩⟩
  · exact fun _ => ⟨0,fun a b _ (e : a = b) => e ▸ B.self _ _⟩
  intro n S ok R
  obtain ⟨M,same,early,within⟩ := B.diameter ok
  let T : Menu E n := {
    Q := fun v => P (n + M v)
    sub := fun _ => sub _
    same := fun v w e => by rw [same v w e]
    early := fun v m l u => by
      rw [early (paste m v u) v (fun i hi => by simp [paste,lt_of_lt_of_le hi l])] }
  have near (v : Seq) (a : X × Seq) (e : J n v a.2) : R.p a ∈ B.W (M v) a.1 := by
    obtain ⟨w,hw⟩ := R.hit a
    exact within v a (R.p a,w) e hw
  refine ⟨T,?_,?_⟩
  · intro v
    refine ⟨M v + d (n + M v) (v n) + M v,?_⟩
    intro a b pref e
    have ma := early a.2 v (fun i hi => pref i (by omega))
    have mb := (same a.2 b.2 e.1).symm.trans ma
    have mid := hd (n + M a.2) (a.2 n) (R.p a) (R.p b) e.2
    rw [ma,pref n (Nat.lt_succ_self n)] at mid
    have left := near a.2 a (J.refl _ _)
    have right := near b.2 b (J.refl _ _)
    rw [ma] at left
    rw [mb] at right
    exact B.triangle (B.triangle left mid) (B.symm right)
  · intro x v
    apply (bound x (n + M v)).mono
    intro t ht
    apply ht.subset
    rintro _ ⟨a,ha,rfl⟩
    exact B.mono (show n + 1 + M v ≤ n + M v + 1 by omega)
      (B.triangle (show a.1 ∈ B.W (n+1) x from ha.1) (near v a ha.2))

end OccasionalBounds
