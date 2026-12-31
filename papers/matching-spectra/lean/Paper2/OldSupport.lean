import Paper2.LiftColors
import Paper2.FiniteMotion

/-! §6.2. Counting the finite states and taking rational frequencies on
their lifted fibers gives the required totals and positive test charges. -/

noncomputable section
open Classical
namespace Paper2.Rooted.Scheme
open Marks
variable {S K I P : Type} {d n : ℕ} {M : Menu S K I d}
  (A : Scheme M P) (g : M.tags ↪ Fin n) (F : Motion n) (b : P → Bool)

theorem bitAct_fst (k : M.tags) (x : P × F.X) :
    (A.act g F k x).1 = A.perm k x.1 := by
  by_cases h : M.rules.has (A.label x.1) k
  · simp only [act,ite_eq_left h]
  · simp only [act,ite_eq_right h,A.off _ _ h]

theorem bitWalk_fst (w : List M.tags) (x : P × F.X) :
    (walk (A.act g F) w x).1 = walk A.perm w x.1 :=
  map_walk (f := Prod.fst) (A.bitAct_fst g F) _ _

def bitTree (x : P × F.X) := M.rules.fromAction (A.act g F) (A.label ∘ Prod.fst)
  (b ∘ Prod.fst) (A.inv g F) (fun _ _ h => ite_eq_right h) (A.good g F) x

theorem bit_step (k : M.tags) (x : P × F.X) :
    A.bitTree g F b (A.act g F k x) = M.rules.turn k (A.bitTree g F b x) := by
  apply Subtype.ext
  funext w
  change (A.label (walk (A.act g F) w (A.act g F k x)).1,
    b (walk (A.act g F) w (A.act g F k x)).1) =
    (A.label (walk (A.act g F) (w ++ [k]) x).1,
      b (walk (A.act g F) (w ++ [k]) x).1)
  rw [walk_append]
  rfl

theorem forget_live (x : P × F.X) (w : List M.tags)
    (h : Live M.rules.turn (A.bitTree g F b x) w) :
    Live M.rules.turn (A.tree g F x) w := by
  induction w with
  | nil => trivial
  | cons k w ih =>
    have hk := (M.rules.turn_ne_iff _ _).mp h.2
    rw [← map_walk (A.bit_step g F b)] at hk
    refine ⟨ih h.1,(M.rules.turn_ne_iff _ _).mpr ?_⟩
    rw [← map_walk (A.tree_step g F)]
    exact hk

def colored (z : Marked (A.act g F) d) : M.rules.Full :=
  ⟨(A.bitTree g F b z.val.1,z.val.2),by
    have h := (A.mark g F z).property
    refine ⟨?_,h.2.1,?_⟩
    · intro w k u hk
      apply h.1
      change walk M.rules.turn w (A.tree g F z.val.1) ∉ _
      change walk M.rules.turn w (A.bitTree g F b z.val.1) ∉ _ at hk
      rw [← map_walk (A.tree_step g F)]
      rw [← map_walk (A.bit_step g F b)] at hk
      exact hk
    · intro w v j hn hj hc hl
      apply h.2.2 w v j hn hj hc
      change Live M.rules.turn (walk M.rules.turn w (A.tree g F z.val.1)) v
      change Live M.rules.turn (walk M.rules.turn w (A.bitTree g F b z.val.1)) v at hl
      rw [← map_walk (A.tree_step g F)]
      rw [← map_walk (A.bit_step g F b)] at hl
      exact A.forget_live g F b _ _ hl⟩

theorem reroot_colored (k : M.tags) (z : Marked (A.act g F) d) :
    A.colored g F b (reroot k z) = M.rules.move k (A.colored g F b z) :=
  Subtype.ext (Prod.ext (A.bit_step g F b k _) rfl)


private theorem walk_cont [TopologicalSpace P] [DiscreteTopology P] (p : P)
    (w : List M.tags) : Continuous fun x => walk (A.act g F) w (p,x) := by
  induction w with
  | nil => exact continuous_const.prodMk continuous_id
  | cons i w ih =>
    change Continuous fun x => A.act g F i (walk (A.act g F) w (p,x))
    by_cases h : M.rules.has (A.label (walk A.perm w p)) i
    · simp only [act,bitWalk_fst,ite_eq_left h]
      exact continuous_const.prodMk ((F.ρ _).continuous.comp ih.snd)
    · simp only [act,bitWalk_fst,ite_eq_right h]
      exact ih

variable [Fintype P] [Finite S] [TopologicalSpace S] [DiscreteTopology S]

/-- Continuous equivariant marking, keeping the specified marks on the inner ball. -/
theorem lift_with (on : P → Prop) (l : P → ∀ j, Palette d j) (N : ℕ)
    (hp : ∀ j, j ≤ N → ∀ x y : P × F.X, y ∈ near (A.act g F) j x →
      on x.1 → on y.1 → l x.1 j ≠ l y.1 j) :
    ∃ q : P → F.X → M.rules.Full, (∀ p, Continuous (q p)) ∧
      (∀ p x, M.state (q p x) = A.label p) ∧
      (∀ i p, ∃ f : F.X → F.X, (∀ V, IsClopen V → F.mass (f ⁻¹' V) = F.mass V) ∧
        ∀ x, M.graph.turn i (q p x) = q (A.swap i p) (f x)) ∧
      ∀ p x, (∀ w, (q p x).val.1.val w =
        (A.label (walk A.perm w p), b (walk A.perm w p))) ∧
        ∀ w j, j ≤ N → on (walk A.perm w p) → (q p x).val.2 w j = l (walk A.perm w p) j := by
  let : TopologicalSpace P := ⊥
  let : DiscreteTopology P := discreteTopology_bot _
  choose c hc good fixed using fun j => A.color g F j (fun p => j ≤ N ∧ on p)
    (fun p => l p j) (fun x y h hx hy => hp j hx.1 x y h hx.2 hy.2)
  let marks (z : P × F.X) (w : List M.tags) (j : ℕ) := c j (walk (A.act g F) w z)
  let m (z : P × F.X) : Marked (A.act g F) d :=
    ⟨(z,marks z),fun w v h => funext fun j => congrArg (c j) h,
      fun _ _ j h => good j _ _ h⟩
  have hr (k) (z) : m (A.act g F k z) = reroot k (m z) := by
    apply Subtype.ext
    refine Prod.ext rfl (funext fun w => funext fun j => ?_)
    change c j (walk (A.act g F) w (A.act g F k z)) = c j (walk (A.act g F) (w ++ [k]) z)
    rw [walk_append]
    rfl
  let q (p : P) (x : F.X) := A.colored g F b (m (p,x))
  have hs (p) (x) : M.state (q p x) = A.label p := rfl
  have he (p x w) : (q p x).val.1.val w = (A.label (walk A.perm w p), b (walk A.perm w p)) := by
    change (A.label (walk (A.act g F) w (p,x)).1, b (walk (A.act g F) w (p,x)).1) = _
    rw [bitWalk_fst]
  refine ⟨q,?_,hs,?_,fun p x => ⟨he p x,?_⟩⟩
  · intro p
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      refine continuous_pi fun w => ?_
      exact continuous_const.congr fun x => (he p x w).symm
    · exact continuous_pi fun w => continuous_pi fun j => (hc j).comp (A.walk_cont g F p w)
  · intro i p
    by_cases h : M.seen (A.label p) i
    · obtain ⟨k,hk,he⟩ := h
      refine ⟨F.ρ (g k),F.inv _,fun x => ?_⟩
      have ha : M.rules.has (M.state (q p x)) k := (hs p x).symm ▸ hk
      have heq := hr k (p,x)
      simp only [act,ite_eq_left hk] at heq
      change M.step i (q p x) = _
      rw [M.step_eq _ k ha he,A.swap_eq _ _ k hk he]
      unfold q
      rw [heq,A.reroot_colored]
    · refine ⟨id,fun _ _ => rfl,fun x => ?_⟩
      change M.step i (q p x) = q (A.swap i p) x
      have hn : ¬ M.seen (M.state (q p x)) i := by rw [hs]; exact h
      rw [Menu.step,dite_eq_right hn,swap,dite_eq_right h]
  · intro w j hj ho
    change c j (walk (A.act g F) w (p,x)) = _
    rw [fixed j _ (by rw [bitWalk_fst]; exact ⟨hj,ho⟩),bitWalk_fst]

end Paper2.Rooted.Scheme
