import ExceptionalSets.History

/-! §4. A family of isometries that accounts for each visit, with repetitions.
D records the restrictions already imposed at coarser scales. -/
noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p} {P : Program p}
variable {s k m : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

def Stable (s : ℕ) (D : ℤ_[p] → ℤ_[p] → Prop) :=
  ∀ ⦃x y z⦄, y ∈ ball s x → D y z → D x z

def Near (s : ℕ) (f : ℤ_[p] → ℤ_[p]) := ∀ x, f x ∈ ball s x

def Move (T : Pair p) (P : Program p) (s : ℕ) (D : ℤ_[p] → ℤ_[p] → Prop) (f : ℤ_[p] → ℤ_[p]) (k : ℕ) :=
  Isometry f ∧ ∃ v : ℕ → ℤ_[p] → ℤ_[p], (∀ j, Isometry (v j)) ∧
    ∀ x, ∃ (w : Path T) (a : ℕ → ℕ), InjOn a (Iic w.len) ∧
      (∀ y ∈ ball s x, P.accepts (w.edges y)) ∧
      ∀ y ∈ ball s x, w.atTime w.len y = f y ∧
        ∀ i ≤ w.len, a i < k ∧ D y (w.atTime i y) ∧ w.atTime i y = v (a i) y

theorem metric_ball (h : Isometry f) {x y : ℤ_[p]} :
    f y ∈ ball s (f x) ↔ y ∈ ball s x := by
  rw [ball_closed,ball_closed,Metric.mem_closedBall,Metric.mem_closedBall,h.dist_eq]

theorem Move.weaken (h : Move T P s D f k) (le : k ≤ m) : Move T P s D f m := by
  obtain ⟨hf,v,hv,hw⟩ := h
  refine ⟨hf,v,hv,fun x => ?_⟩
  obtain ⟨w,a,ha,ok,pref⟩ := hw x
  exact ⟨w,a,ha,ok,fun y hy => ⟨(pref y hy).1,fun i hi =>
    ⟨lt_of_lt_of_le ((pref y hy).2 i hi).1 le,((pref y hy).2 i hi).2⟩⟩⟩

theorem Move.refineAt {r : ℕ} (h : Move T P s D f k) (le : s ≤ r) : Move T P r D f k := by
  obtain ⟨hf,v,hv,hw⟩ := h
  refine ⟨hf,v,hv,fun x => ?_⟩
  obtain ⟨w,a,ha,ok,pref⟩ := hw x
  exact ⟨w,a,ha,fun _ hy => ok _ (coarser le hy),fun _ hy => pref _ (coarser le hy)⟩

theorem Move.join {r : ℕ} (h : Move T P s D f k) (t : Move T P s D g m)
    (st : Stable r D) (fix : Near r f) : Move T P s D (g ∘ f) (k+m) := by
  obtain ⟨hf,u,hu,hw⟩ := h
  obtain ⟨hg,v,hv,ht⟩ := t
  refine ⟨hg.comp hf,fun j => if j < k then u j else v (j-k) ∘ f,fun j => ?_,fun x => ?_⟩
  · dsimp only
    split
    · exact hu _
    · exact (hv _).comp hf
  obtain ⟨w,a,ha,aw,pw⟩ := hw x
  obtain ⟨l,b,hb,al,pl⟩ := ht (f x)
  let c := fun i => if i ≤ w.len then a i else k+b (i-w.len)
  refine ⟨w.join l,c,?_,?_,fun y hy => ?_⟩
  · intro i hi j hj eq
    change i ≤ w.len + l.len at hi
    change j ≤ w.len + l.len at hj
    have bound (n) (hn : n ≤ w.len) : a n < k := ((pw x rfl).2 n hn).1
    unfold c at eq
    split_ifs at eq with u v v
    · exact ha u v eq
    · have := bound i u; omega
    · have := bound j v; omega
    · have t : i-w.len = j-w.len := hb (show i-w.len ≤ l.len by omega)
        (show j-w.len ≤ l.len by omega) (by omega)
      omega
  · intro y hy
    rw [Path.edges_join,(pw y hy).1]
    exact P.join (aw y hy) (al _ ((metric_ball hf).mpr hy))
  have e := (pw y hy).1
  have q := pl (f y) ((metric_ball hf).mpr hy)
  refine ⟨by rw [Path.join_end,e,q.1]; rfl,fun i hi => ?_⟩
  change i ≤ w.len + l.len at hi
  by_cases he : i ≤ w.len
  · obtain ⟨lt,d,eq⟩ := (pw y hy).2 i he
    simp only [Path.join,c,ite_eq_left he,ite_eq_left lt]
    exact ⟨by omega,d,eq⟩
  obtain ⟨lt,d,eq⟩ := q.2 (i-w.len) (by omega)
  simp only [Path.join,c,ite_eq_right he,ite_eq_right (show ¬ k+b (i-w.len) < k by omega),
    Nat.add_sub_cancel_left,Homeomorph.trans_apply,e,Function.comp_apply]
  exact ⟨by omega,st (fix y) d,eq⟩

end ExceptionalSets
