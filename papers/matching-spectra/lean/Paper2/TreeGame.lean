import Paper2.Exceptional
import Paper2.Coverage
import Paper2.Martin

/-!
Appendix A.3. The data about the trees are independent of the matching and
of k. A play is decoded at the source endpoint. The last summand denotes
unused kinds. R and T are respectively
the rigid and nonrigid rooted types. A move label includes the edge mark.
-/

noncomputable section
open Classical
namespace Paper2.EdgeGame
open Marks

abbrev Run := Play ℕ × Play ℕ

def levelBits (b : ℕ → Bool) : Play ℕ := fun i => (b i).toNat

/-- Descend a half-tree, remembering the color excluded on entry.
Only consecutive colors must differ. A rooted type may recur. -/
inductive HalfLevel {T C : Type} [MeasurableSpace T] {d : ℕ}
    (s : Moves C T d) (x : T) (c : C) : ℕ → T → C → Prop where
  | root : HalfLevel s x c 0 x c
  | next {n y i j} : HalfLevel s x c n y i → j ≠ i → y ∈ s.dom j →
      HalfLevel s x c (n+1) (s.total j y) j

theorem orbit_level {T C : Type} [MeasurableSpace T] {d : ℕ}
    {s : Moves C T d} {f : T → C} (legal : ∀ x, x ∈ s.dom (f x))
    (forward : ∀ x, f (s.nextPoint f x) ≠ f x)
    {x c} (start : f x ≠ c) (j : ℕ) :
    ∃ i, HalfLevel s x c j ((s.nextPoint f)^[j] x) i ∧ f ((s.nextPoint f)^[j] x) ≠ i := by
  induction j with
  | zero => exact ⟨c,.root,start⟩
  | succ j ih =>
    obtain ⟨i,hi,hf⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨_,.next hi hf (legal _),forward _⟩

/-- The bits of a half-tree read at every position in the level. -/
def LevelLabel {T C : Type} [MeasurableSpace T] {d : ℕ} (s : Moves C T d)
    (bit : T → Bool) (x : T) (c : C) (b : ℕ → Bool) : Prop :=
  ∀ j y i, HalfLevel s x c j y i → bit y = b j

variable {V I K : Type} [TopologicalSpace V] [MeasurableSpace V]
  {G : Graph V I} {A : Set V} {d k : ℕ}

structure TreeModel (G : Graph V I) (A : Set V) (K : Type) (d : ℕ) where
  C : Type
  R : Type
  T : Type
  [mc : MeasurableSpace C]
  [mr : MeasurableSpace R]
  [mt : MeasurableSpace T]
  [fc : Finite C]
  [nc : Nonempty C]
  [sc : MeasurableSingletonClass C]
  [sr : MeasurableSpace.CountablySeparated R]
  [st : MeasurableSpace.CountablySeparated T]
  r : Moves C R d
  s : Moves C T d
  returns : ∀ x, ∃ w, HasReducedReturn s.total (walk s.total w x)
  bit : T → Bool
  tag : K → C
  color : K → I
  read : K → Run → R ⊕ (T ⊕ Unit)
  measurable_read : ∀ e, Measurable (read e)
  embed : Marked r.total d → V
  measurable_embed : Measurable embed
  rigidEdge : ∀ e u x, read e u = .inl x → x ∈ r.dom (tag e) ∧
    ∀ y : Marked r.total d, y.val.1 = x →
      embed y ∈ A ∧ embed y ∈ G.active (color e) ∧
      embed (reroot (tag e) y) = G.turn (color e) (embed y)
  /-- Decoding a reserved code labels every vertex of that depth
  in the player's own half. -/
  depths : ∀ e b v x,
    (read e (levelBits b,v) = .inr (.inl x) → LevelLabel s bit x (tag e) b) ∧
    (read e (v,levelBits b) = .inr (.inl x) →
      LevelLabel s bit (s.total (tag e) x) (tag e) b)

attribute [instance] TreeModel.mc TreeModel.mr TreeModel.mt TreeModel.fc TreeModel.nc
  TreeModel.sc TreeModel.sr TreeModel.st

namespace TreeModel
variable (D : TreeModel G A K d)

/-- Selections are constructed once for the whole model, before a load is given. -/
structure Choices where
  mark : D.R → Marked D.r.total d
  measurable_mark : Measurable mark
  base : ∀ x, (mark x).val.1 = x
  commute : ∀ i x, x ∈ D.r.dom i → mark (D.r.total i x) = reroot i (mark x)
  a : D.T → D.C
  measurable_a : Measurable a
  legal : ∀ x, x ∈ D.s.dom (a x)
  forward : ∀ x, a (D.s.nextPoint a x) ≠ a x
  periodic : ∀ x, EventuallyPeriodic (fun j => D.bit ((D.s.nextPoint a)^[j] x))

theorem choices : Nonempty D.Choices := by
  obtain ⟨ι,hm,hb,he⟩ := D.r.exists_iota
  obtain ⟨a,ha,hl,hf,_,hp⟩ := D.s.direction_of_returns D.bit D.returns
  refine ⟨⟨ι,hm,hb,?_,a,ha,hl,hf,hp⟩⟩
  intro i x hx
  rw [D.r.total_on i ⟨x,hx⟩]
  exact he i ⟨x,hx⟩

variable {D}
namespace Choices
variable (L : D.Choices)

def payoff (w : V → I → ℕ) (k : ℕ) (e : K) : D.R ⊕ (D.T ⊕ Unit) → ℤ :=
  Sum.elim (fun x => w (D.embed (L.mark x)) (D.color e))
    (Sum.elim (fun x => if L.a x = D.tag e then (k : ℤ) + 1
      else if L.a (D.s.total (D.tag e) x) = D.tag e then -1 else 0) (fun _ => 0))

def score (w : V → I → ℕ) (k : ℕ) : Score K ℕ :=
  fun e u v => L.payoff w k e (D.read e (u,v))

variable {w : V → I → ℕ}

theorem measurable_score (hw : Measurable w) (e : K) :
    Measurable (Function.uncurry (L.score w k e)) := by
  suffices Measurable (L.payoff w k e) from this.comp (D.measurable_read e)
  apply Measurable.sumElim
  · exact measurable_of_countable (f := Nat.cast (R := ℤ)) |>.comp
      ((measurable_pi_apply (D.color e)).comp
        (hw.comp (D.measurable_embed.comp L.measurable_mark)))
  apply Measurable.sumElim _ measurable_const
  apply Measurable.ite (L.measurable_a (measurableSet_singleton _)) measurable_const
  exact Measurable.ite ((L.measurable_a.comp (D.s.measurable_total _))
    (measurableSet_singleton _)) measurable_const measurable_const

theorem along_half {x : D.T} {c : D.C} {b : ℕ → Bool}
    (hb : LevelLabel D.s D.bit x c b) (hx : L.a x ≠ c) : EventuallyPeriodic b := by
  have he : (fun j => D.bit ((D.s.nextPoint L.a)^[j] x)) = b := by
    funext j
    obtain ⟨i,hi,_⟩ := orbit_level L.legal L.forward hx j
    exact hb j _ i hi
  exact he ▸ L.periodic x

/-- The edge bound alone suffices for the bit argument. -/
theorem control_of_bound
    (bound : ∀ e p x, D.read e p = .inl x →
      ∀ y : Marked D.r.total d, y.val.1 = x → w (D.embed y) (D.color e) ≤ k) :
    BitControl (L.score w k) k := by
  apply BitControl.of_reserved
  · intro e b v h
    change L.payoff w k e (D.read e (levelBits b,v)) < 0 at h
    rcases hr : D.read e (levelBits b,v) with x | (x | x) <;> rw [hr] at h
    · simp [payoff] at h; omega
    · simp only [payoff,Sum.elim_inr,Sum.elim_inl] at h
      have ht : L.a (D.s.total (D.tag e) x) = D.tag e := by
        split at h <;> [omega; split at h <;> [assumption; omega]]
      apply L.along_half ((D.depths e b v x).1 hr)
      intro he
      have hf := L.forward x
      rw [Moves.nextPoint,he,ht] at hf
      exact hf rfl
    · simp [payoff] at h
  · intro e b v h
    change (k : ℤ) < L.payoff w k e (D.read e (v,levelBits b)) at h
    rcases hr : D.read e (v,levelBits b) with x | (x | x) <;> rw [hr] at h
    · have hb := bound _ _ _ hr _ (L.base x)
      simp only [payoff,Sum.elim_inl] at h
      omega
    · simp only [payoff,Sum.elim_inr,Sum.elim_inl] at h
      have ht : L.a x = D.tag e := by
        split at h <;> [assumption; split at h <;> omega]
      apply L.along_half ((D.depths e b v x).2 hr)
      have hf := L.forward x
      rw [Moves.nextPoint,ht] at hf
      exact hf
    · simp [payoff] at h; omega

end Choices
end TreeModel
end Paper2.EdgeGame
