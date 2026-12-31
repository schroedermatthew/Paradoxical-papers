import Paper8.FiberPaths

/-! §8.4. One round keeps already assigned vertices and forbids one
terminal bit on the next layer. The second round excludes the other
bit, leaving no short route from an unmatched vertex to a vacancy. -/

open scoped Classical
noncomputable section
namespace Paper8.Fiber.Selection.Graph.State
variable {V : Type} [TopologicalSpace V] {G : Graph V}
    (M : State G) (b : Bool) (d : ℕ)

private def take (A : Port → Prop) (i : Port) : Prop :=
  ∃ h : ∃ j, A j, h.choose = i

private lemma taken {A i} (h : take A i) : A i := by
  obtain ⟨h,rfl⟩ := h
  exact h.choose_spec

def next (x : V) (i : Port) :=
  take (M.offered b d x) i ∨ ¬ M.active b d x ∧ M.uses x i

lemma pass {x i y j} (h : M.next b d x i) (e : G.edge x i y j) (u : M.uses y j) :
    M.active b d y := by
  rcases h with h|h
  · rcases M.alternatives b d (taken h) with ⟨f,_⟩|⟨z,k,t,_,a⟩
    · exact (f.2 ⟨y,j,e,u⟩).elim
    · exact (G.unique t e).1 ▸ a
  · exact (M.valid e h.2 u).elim

lemma clear {x i y j} (e : G.edge x i y j) (h : M.next b d x i)
    (k : M.next b d y j) : ¬ M.uses y j := by
  intro u
  rcases k with k|k
  · exact M.different b d (taken k) u
  · exact k.1 (M.pass b d h e u)

lemma terminal {x i y j} (e : G.edge x i y j) (h : M.next b d x i)
    (nx : ¬ M.uses x i) (ny : ¬ M.uses y j) : G.bit x i = b := by
  rcases h with h | h
  · rcases M.alternatives b d (taken h) with ⟨_,eq⟩|⟨z,k,t,u,_⟩
    · exact eq
    · obtain ⟨rfl,rfl⟩ := G.unique t e
      exact (ny u).elim
  · exact (nx h.2).elim

def advance : State G where
  uses := M.next b d
  localTest i := (vector_lc _ (M.offered_lc b d)).comp₂ (M.localTest i)
    (fun A c => take A i ∨ ¬(∃ j, A j) ∧ c)
  single := by
    rintro x i j (⟨u,rfl⟩|⟨h,i⟩) (⟨v,rfl⟩|⟨k,j⟩)
    · rfl
    · exact (k u).elim
    · exact (h v).elim
    · exact M.single i j
  valid := by
    intro x i y j e h k
    have ny := M.clear b d e h k
    have nx := M.clear b d (G.flip e) k h
    exact G.opposite e ((M.terminal b d e h nx ny).trans
      (M.terminal b d (G.flip e) k ny nx).symm)

lemma kept {x} (h : (M.advance b d).idle x) : M.idle x ∧ ¬ M.active b d x := by
  have n : ¬ M.active b d x := fun a => h ⟨a.choose,Or.inl ⟨a,rfl⟩⟩
  exact ⟨fun ⟨i,u⟩ => h ⟨i,Or.inr ⟨n,u⟩⟩,n⟩

def clean := ∀ n < d, ∀ x, M.ball n x → ∀ i, ¬ M.vacant x i

lemma old_ball (hc : M.clean d) {n : ℕ} (le : n ≤ d) {x : V}
    (h : (M.advance b d).ball n x) : M.ball n x ∧ ¬ M.active b d x := by
  induction n generalizing x with
  | zero => exact M.kept b d h
  | succ n ih =>
    rcases h with h|⟨i,u,y,j,e,t⟩
    · exact ⟨Or.inl (M.kept b d h).1,(M.kept b d h).2⟩
    obtain ⟨hy,ny⟩ := ih (by omega) t
    rcases u with u|u
    · rcases M.alternatives b d (taken u) with ⟨f,_⟩|⟨z,k,t,_,a⟩
      · apply (hc n le y hy j _).elim
        refine ⟨fun v => f.2 ⟨_,_,e,v⟩,?_⟩
        rintro ⟨z,k,hz,hk⟩
        obtain ⟨rfl,rfl⟩ := G.unique hz (G.flip e)
        exact f.1 hk
      · exact (ny ((G.unique t e).1 ▸ a)).elim
    · exact ⟨Or.inr ⟨i,u.2,y,j,e,hy⟩,u.1⟩

lemma old_vacant {x i} (hn : ¬ M.active b d x)
    (h : (M.advance b d).vacant x i) : M.vacant x i := by
  refine ⟨fun u => h.1 (Or.inr ⟨hn,u⟩),?_⟩
  rintro ⟨y,j,e,u⟩
  exact h.2 ⟨y,j,e,Or.inr ⟨fun a => hn (M.backward b d e u a),u⟩⟩

lemma clean_advance (hc : M.clean d) : (M.advance b d).clean d := by
  intro n lt x hx i hi
  obtain ⟨a,b'⟩ := M.old_ball b d hc lt.le hx
  exact hc n lt _ a _ (M.old_vacant b d b' hi)

lemma excluded (hc : M.clean d) {x i} (hx : (M.advance b d).ball d x)
    (hi : (M.advance b d).vacant x i) : G.bit x i ≠ b := by
  obtain ⟨t,n⟩ := M.old_ball b d hc le_rfl hx
  exact fun h => n ⟨i,⟨0,by omega⟩,t,M.old_vacant b d n hi,h⟩

theorem improve : ∃ N : State G, N.clean d ∧ ∀ x, N.idle x → M.idle x := by
  induction d with
  | zero => exact ⟨M,fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => h⟩
  | succ d ih =>
    obtain ⟨N,hn,old⟩ := ih
    let L := N.advance false d
    have hl : L.clean d := N.clean_advance false d hn
    refine ⟨L.advance true d,?_,fun x h =>
      old x (N.kept false d (L.kept true d h).1).1⟩
    intro n lt x hx i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h|rfl
    · exact L.clean_advance true d hl n h x hx i hi
    · have e := L.excluded true _ hl hx hi
      obtain ⟨t,k⟩ := L.old_ball true _ hl le_rfl hx
      have f := N.excluded false _ hn t (L.old_vacant true _ k hi)
      cases h : G.bit x i
      · exact f h
      · exact e h

end Paper8.Fiber.Selection.Graph.State
