import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Paper7.CoveredWeights

/-! # Paper 7, §12.2. The root type determines the uncolored interior

The type of a vertex prescribes the number of its neighbors of each type.
At a new vertex remove the edge just traversed and match the remaining
neighbors by type, one sphere after the other. -/

open Classical Set SimpleGraph
namespace Paper7.Typed

variable {V V' L : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The neighbors of v one step farther from the root. -/
def kids (G : SimpleGraph V) (r v : V) : Set V :=
  {u | G.Adj v u ∧ G.dist r u = G.dist r v + 1}

theorem parent (hG : G.IsTree) (r : V) {v : V} (h : v ≠ r) : ∃ u, v ∈ kids G r u := by
  obtain ⟨p,hp⟩ := hG.connected.exists_walk_length_eq_dist v r
  cases p with
  | nil => exact (h rfl).elim
  | @cons _ u _ a q =>
    refine ⟨u,a.symm,?_⟩
    rw [Walk.length_cons] at hp
    have le := dist_le q
    rw [dist_comm,G.dist_comm (u := r)]
    have e := hG.dist_eq_dist_add_one_of_adj r a
    rw [G.dist_comm (u := r),G.dist_comm (u := r)] at e
    omega

theorem parent_unique (hG : G.IsTree) {r u w v : V} (hu : v ∈ kids G r u) (hw : v ∈ kids G r w) :
    u = w := by
  have path : ∀ {a}, v ∈ kids G r a → ∃ p : G.Walk r a, ∃ h : G.Adj a v, (p.concat h).IsPath := by
    intro a ha
    obtain ⟨p,hp⟩ := hG.connected.exists_walk_length_eq_dist r a
    exact ⟨p,ha.1,Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_concat,hp,ha.2])⟩
  obtain ⟨p,a,hp⟩ := path hu
  obtain ⟨q,b,hq⟩ := path hw
  obtain ⟨e,_⟩ := Walk.concat_inj ((hG.existsUnique_path r v).unique hp hq)
  exact e

/-- The number of neighbors of each type depends only on the type. -/
def Follows (G : SimpleGraph V) (t : V → L) (N : L → L → ℕ) : Prop :=
  ∀ v l, {u | G.Adj v u ∧ t u = l}.encard = N (t v) l

variable {t : V → L} {t' : V' → L} {N : L → L → ℕ}

theorem at_root (hG : G.IsTree) (h : Follows G t N) (r : V) (l : L) :
    {u ∈ kids G r r | t u = l}.encard = N (t r) l := by
  rw [← h r l]
  congr 1
  ext u
  refine ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,?_⟩,a.2⟩⟩
  have e := hG.dist_eq_dist_add_one_of_adj r a.1
  rw [G.dist_self] at e ⊢
  omega

/-- Remove the arrival slot from the prescribed list. -/
theorem below (hG : G.IsTree) (h : Follows G t N) {r u v : V} (hv : v ∈ kids G r u) (l : L) :
    {w ∈ kids G r v | t w = l}.encard + (if t u = l then 1 else 0) = N (t v) l := by
  have all : {w | G.Adj v w ∧ t w = l} = {w ∈ kids G r v | t w = l} ∪ {w | w = u ∧ t w = l} := by
    ext w
    constructor
    · intro a
      rcases hG.dist_eq_dist_add_one_of_adj r a.1 with e | e
      · exact .inr ⟨parent_unique hG ⟨a.1.symm,e⟩ hv,a.2⟩
      · exact .inl ⟨⟨a.1,e⟩,a.2⟩
    · rintro (a | ⟨rfl,a⟩)
      · exact ⟨a.1.1,a.2⟩
      · exact ⟨hv.1.symm,a⟩
  have apart : Disjoint {w ∈ kids G r v | t w = l} {w | w = u ∧ t w = l} := by
    rw [Set.disjoint_left]
    rintro w a ⟨rfl,_⟩
    have x := a.1.2
    have y := hv.2
    omega
  rw [← h v l,all,encard_union_eq apart]
  congr 1
  split_ifs with e
  · rw [show {w | w = u ∧ t w = l} = {u} by ext w; simp; rintro rfl; exact e,encard_singleton]
  · rw [show {w | w = u ∧ t w = l} = ∅ by ext w; simp; rintro rfl; exact e,encard_empty]

theorem matching [Nonempty V'] {K : Set V} {K' : Set V'} (fin : ∀ l, {u ∈ K | t u = l}.Finite)
    (card : ∀ l, {u ∈ K | t u = l}.encard = {u ∈ K' | t' u = l}.encard) :
    ∃ f : V → V', BijOn f K K' ∧ ∀ u ∈ K, t' (f u) = t u := by
  choose g hg using fun l => (fin l).exists_bijOn_of_encard_eq (card l)
  have typed : ∀ u ∈ K, t' (g (t u) u) = t u := fun u hu => ((hg (t u)).mapsTo ⟨hu,rfl⟩).2
  refine ⟨fun u => g (t u) u,⟨fun u hu => ((hg (t u)).mapsTo ⟨hu,rfl⟩).1,?_,?_⟩,typed⟩
  · intro u hu w hw e
    have eq : t w = t u := (typed w hw).symm.trans ((congrArg t' e).symm.trans (typed u hu))
    refine (hg (t u)).injOn ⟨hu,rfl⟩ ⟨hw,eq⟩ ?_
    change g (t u) u = g (t w) w at e
    rwa [eq] at e
  · intro u' hu'
    obtain ⟨u,hu,e⟩ := (hg (t' u')).surjOn ⟨hu',rfl⟩
    exact ⟨u,hu.1,by change g (t u) u = u'; rw [hu.2]; exact e⟩

/-- Two trees with the same finite numbers of neighbors of each type and
the same type at the root are isomorphic as rooted typed trees. -/
theorem rooted_iso (hG : G.IsTree) (hG' : G'.IsTree) (h : Follows G t N) (h' : Follows G' t' N)
    (r : V) (r' : V') (root : t' r' = t r) :
    ∃ e : G ≃g G', e r = r' ∧ ∀ v, t' (e v) = t v := by
  have : Nonempty V' := ⟨r'⟩
  let K := kids G r
  let K' := kids G' r'
  let good := fun (u : V) (u' : V') (f : V → V') =>
    BijOn f (K u) (K' u') ∧ ∀ w ∈ K u, t' (f w) = t w
  let σ : V → V' → V → V' := fun u u' => if m : ∃ f, good u u' f then m.choose else fun _ => r'
  have hσ : ∀ {u u'}, (∃ f, good u u' f) → good u u' (σ u u') := by
    intro u u' m
    change good u u' (if m : ∃ f, good u u' f then m.choose else fun _ => r')
    rw [dite_eq_left m]
    exact m.choose_spec
  let par : V → V := fun v => if m : ∃ u, v ∈ K u then m.choose else r
  have hpar : ∀ {u v}, v ∈ K u → par v = u := by
    intro u v hv
    have m : ∃ u, v ∈ K u := ⟨u,hv⟩
    change (if m : ∃ u, v ∈ K u then m.choose else r) = u
    rw [dite_eq_left m]
    exact parent_unique hG m.choose_spec hv
  let F : ℕ → V → V' := fun k => Nat.rec (fun _ => r') (fun _ f v => σ (par v) (f (par v)) v) k
  let f : V → V' := fun v => F (G.dist r v) v
  have f_root : f r = r' := by
    change F (G.dist r r) r = r'
    rw [G.dist_self]
    rfl
  have step : ∀ {u v}, v ∈ K u → f v = σ u (f u) v := by
    intro u v hv
    change F (G.dist r v) v = σ u (F (G.dist r u) u) v
    rw [hv.2]
    change σ (par v) (F (G.dist r u) (par v)) v = _
    rw [hpar hv]
  have finite : ∀ v l, {u ∈ K v | t u = l}.Finite := fun v l =>
    (finite_of_encard_eq_coe (h v l)).subset fun u hu => ⟨hu.1.1,hu.2⟩
  have ok : ∀ n v, G.dist r v = n → t' (f v) = t v ∧ G'.dist r' (f v) = n ∧
      good v (f v) (σ v (f v)) := by
    intro n
    induction n with
    | zero =>
      intro v hv
      obtain rfl : r = v := (hG.connected r v).dist_eq_zero_iff.mp hv
      rw [f_root]
      refine ⟨root,G'.dist_self,hσ (matching (finite r) fun l => ?_)⟩
      rw [at_root hG h,at_root hG' h',root]
    | succ n ih =>
      intro v hv
      have ne : v ≠ r := by rintro rfl; rw [G.dist_self] at hv; omega
      obtain ⟨u,hu⟩ := parent hG r ne
      obtain ⟨tu,du,m,typed⟩ := ih u (by have := hu.2; omega)
      have fv := step hu
      have into : f v ∈ K' (f u) := fv ▸ m.mapsTo hu
      have tv : t' (f v) = t v := by rw [fv]; exact typed v hu
      refine ⟨tv,by rw [into.2,du],hσ (matching (finite v) fun l => ?_)⟩
      have a := below hG h hu l
      have b := below hG' h' into l
      rw [tv,tu,← a] at b
      have top : (if t u = l then 1 else 0 : ℕ∞) ≠ ⊤ := by split_ifs <;> simp
      exact ((ENat.addLECancellable_of_ne_top top).inj_left.mp b).symm
  have good_at := fun v => (ok _ v rfl).2.2
  have dist := fun v => (ok _ v rfl).2.1
  have down : ∀ {u v}, v ∈ K u → f v ∈ K' (f u) := fun {u v} hv => by
    rw [step hv]
    exact (good_at u).1.mapsTo hv
  have inj : ∀ n v w, G.dist r v = n → f v = f w → v = w := by
    intro n
    induction n with
    | zero =>
      intro v w hv e
      have hw : G.dist r w = 0 := by rw [← dist w,← e,dist v,hv]
      exact ((hG.connected r v).dist_eq_zero_iff.mp hv).symm.trans
        ((hG.connected r w).dist_eq_zero_iff.mp hw)
    | succ n ih =>
      intro v w hv e
      have hw : G.dist r w = n+1 := by rw [← dist w,← e,dist v,hv]
      have away : ∀ {x}, G.dist r x = n+1 → x ≠ r := by
        rintro x hx rfl
        rw [G.dist_self] at hx
        omega
      obtain ⟨a,ha⟩ := parent hG r (away hv)
      obtain ⟨b,hb⟩ := parent hG r (away hw)
      obtain rfl : a = b := ih a b (by have := ha.2; omega)
        (parent_unique hG' (down ha) (e ▸ down hb))
      exact (good_at a).1.injOn ha hb (by rw [← step ha,← step hb,e])
  have surj : ∀ n v', G'.dist r' v' = n → ∃ v, f v = v' := by
    intro n
    induction n with
    | zero =>
      intro v' hv
      exact ⟨r,f_root.trans ((hG'.connected r' v').dist_eq_zero_iff.mp hv)⟩
    | succ n ih =>
      intro v' hv
      have ne : v' ≠ r' := by rintro rfl; rw [G'.dist_self] at hv; omega
      obtain ⟨u',hu⟩ := parent hG' r' ne
      obtain ⟨u,rfl⟩ := ih u' (by have := hu.2; omega)
      obtain ⟨v,hv,e⟩ := (good_at u).1.surjOn hu
      exact ⟨v,(step hv).trans e⟩
  let e : V ≃ V' := Equiv.ofBijective f
    ⟨fun v w => inj _ v w rfl,fun v' => surj _ v' rfl⟩
  have adj : ∀ v w, G'.Adj (f v) (f w) ↔ G.Adj v w := by
    have one : ∀ v w, f w ∈ K' (f v) → w ∈ K v := by
      intro v w hw
      have ne : w ≠ r := by
        rintro rfl
        have := hw.2
        rw [f_root,G'.dist_self] at this
        omega
      obtain ⟨u,hu⟩ := parent hG r ne
      rwa [inj _ v u rfl (parent_unique hG' hw (down hu))]
    intro v w
    constructor
    · intro a
      rcases hG'.dist_eq_dist_add_one_of_adj r' a with d | d
      · exact (one w v ⟨a.symm,d⟩).1.symm
      · exact (one v w ⟨a,d⟩).1
    · intro a
      rcases hG.dist_eq_dist_add_one_of_adj r a with d | d
      · exact (down (show v ∈ K w from ⟨a.symm,d⟩)).1.symm
      · exact (down (show w ∈ K v from ⟨a,d⟩)).1
  exact ⟨⟨e,fun {v w} => adj v w⟩,f_root,fun v => (ok _ v rfl).1⟩

/-- The interior of §12.2 before the slots are colored. A vertex of type w
receives m i arrows from vertices of type wi and sends b w arrows to vertices
of the parent type. Words are stored in reverse order, so wi is i :: w. The
types of its two ends determine the direction of an arrow. -/
structure Interior (m : Bool → ℕ) (b : List Bool → ℕ) (V : Type*) where
  graph : SimpleGraph V
  tree : graph.IsTree
  type : V → List Bool
  link {u v : V} : graph.Adj u v → (∃ i, type u = i :: type v) ∨ ∃ i, type v = i :: type u
  input (v : V) (i : Bool) : {u | graph.Adj v u ∧ type u = i :: type v}.encard = m i
  output (v : V) (i : Bool) (w : List Bool) : type v = i :: w →
    {u | graph.Adj v u ∧ type u = w}.encard = b (type v)

/-- The number of neighbors of type l at a vertex of type w. -/
def slots (m : Bool → ℕ) (b : List Bool → ℕ) (w l : List Bool) : ℕ :=
  if l = false :: w then m false else if l = true :: w then m true
  else if ∃ i, w = i :: l then b w else 0

theorem Interior.follows {m : Bool → ℕ} {b : List Bool → ℕ} (A : Interior m b V) :
    Follows A.graph A.type (slots m b) := by
  intro v l
  by_cases lf : l = false :: A.type v
  · rw [lf,A.input]
    simp [slots]
  by_cases lt : l = true :: A.type v
  · rw [lt,A.input]
    simp [slots]
  have val : slots m b (A.type v) l =
      if ∃ i, A.type v = i :: l then b (A.type v) else 0 := by
    simp only [slots,lf,lt,ite_false]
  rw [val]
  split_ifs with e
  · obtain ⟨i,hi⟩ := e
    exact A.output v i l hi
  rw [show {u | A.graph.Adj v u ∧ A.type u = l} = ∅ from ?_,encard_empty,Nat.cast_zero]
  rw [eq_empty_iff_forall_notMem]
  rintro u ⟨a,rfl⟩
  rcases A.link a with h | ⟨i,h⟩
  · exact e h
  · cases i
    · exact lf h
    · exact lt h

/-- §12.2. For every assignment of the multiplicities the root type
determines the typed interior up to rooted isomorphism. -/
theorem Interior.unique {m : Bool → ℕ} {b : List Bool → ℕ} (A : Interior m b V)
    (B : Interior m b V') (r : V) (r' : V') (root : B.type r' = A.type r) :
    ∃ e : A.graph ≃g B.graph, e r = r' ∧ ∀ v, B.type (e v) = A.type v :=
  rooted_iso A.tree B.tree A.follows B.follows r r' root

end Paper7.Typed

namespace Paper7.TreeGame.Covered

/-- The same with the multiplicities of the construction. The function ρ
chooses freely between n and n+1 outputs at every word ending in zero. -/
theorem interior_unique {V V' : Type*} (n : ℕ) (ρ : Reservations)
    (A : Typed.Interior (Port.m n) (up n ρ) V) (B : Typed.Interior (Port.m n) (up n ρ) V')
    (r : V) (r' : V') (root : B.type r' = A.type r) :
    ∃ e : A.graph ≃g B.graph, e r = r' ∧ ∀ v, B.type (e v) = A.type v :=
  A.unique B r r' root

end Paper7.TreeGame.Covered
