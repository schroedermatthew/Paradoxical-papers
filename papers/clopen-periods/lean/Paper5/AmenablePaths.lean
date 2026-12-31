import Paper5.Pieces

/-!
# Comparison on three choices with at most two claimants

A vertex has three ports. A port can conflict with at most one other port,
and the two competing ports have opposite colors. Each vertex may select
one port. A partial matching leaves some vertices without a selection.

A vertex reached from an unmatched vertex by following occupied ports
has a unique predecessor. This lets us augment along all shortest paths
of a fixed terminal color at once, with no separation hypothesis on the
space. Compactness is not required here.
-/

noncomputable section
namespace Paper5.Amenable
open Classical

abbrev Port := Fin 3

structure Graph (V : Type*) [TopologicalSpace V] where
  link : V → Port → V → Port → Prop
  symm : ∀ {x i y j}, link x i y j → link y j x i
  unique : ∀ {x i y j z k}, link x i y j → link x i z k → y = z ∧ j = k
  side : V → Port → Bool
  different : ∀ {x i y j}, link x i y j → side x i ≠ side y j
  color : ∀ i, IsLocallyConstant (fun x => side x i)
  test : ∀ i (f : V → Port → Prop), (∀ j, IsLocallyConstant (fun x => f x j)) →
    IsLocallyConstant (fun x => ∃ y j, link x i y j ∧ f y j)

variable {V : Type*} [TopologicalSpace V]

theorem lcExists {ι : Type*} [Finite ι] (p : V → ι → Prop)
    (h : ∀ i, IsLocallyConstant (fun x => p x i)) :
    IsLocallyConstant (fun x => ∃ i, p x i) :=
  (locallyConstant_pi h).comp (fun f => ∃ i, f i)

def pick (p : Port → Prop) : Option Port :=
  if h : ∃ i, p i then some h.choose else none

theorem pick_some {p : Port → Prop} {i : Port} (h : pick p = some i) : p i := by
  unfold pick at h
  split at h
  · rename_i e
    cases h
    exact e.choose_spec
  · contradiction

theorem pick_none {p : Port → Prop} : pick p = none ↔ ¬∃ i, p i := by
  unfold pick
  split <;> simp_all

namespace Graph
variable (G : Graph V)

structure Matching where
  sel : V → Option Port
  lc : IsLocallyConstant sel
  safe : ∀ {x i y j}, G.link x i y j → sel x = some i → sel y ≠ some j

namespace Matching
variable {G} (m : G.Matching)

def reached : ℕ → V → Prop
  | 0, x => m.sel x = none
  | n+1, x => ∃ i, m.sel x = some i ∧ ∃ y j, G.link x i y j ∧ reached n y

def free (x : V) (i : Port) : Prop :=
  m.sel x ≠ some i ∧ ¬ ∃ y j, G.link x i y j ∧ m.sel y = some j

def clean (n : ℕ) : Prop := ∀ d < n, ∀ x, m.reached d x → ∀ i, ¬ m.free x i

theorem lcReached (n : ℕ) : IsLocallyConstant (m.reached n) := by
  induction n with
  | zero => exact m.lc.comp (· = none)
  | succ n ih =>
    simp only [reached]
    exact lcExists _ fun i => m.lc.comp₂ (G.test i (fun y _ => m.reached n y) fun _ => ih)
      (fun v p => v = some i ∧ p)

theorem lcFree (i : Port) : IsLocallyConstant (fun x => m.free x i) :=
  m.lc.comp₂ (G.test i (fun y j => m.sel y = some j) fun j => m.lc.comp (· = some j))
    (fun v p => v ≠ some i ∧ ¬p)

theorem prev {x i y j d} (e : G.link x i y j) (s : m.sel x = some i) (h : m.reached d x) :
    0 < d ∧ m.reached (d-1) y := by
  cases d with
  | zero => simp [reached,s] at h
  | succ d =>
    obtain ⟨i',hs,y',j',e',h'⟩ := h
    have hi := Option.some.inj (hs.symm.trans s)
    subst i'
    rw [(G.unique e e').1]
    exact ⟨Nat.succ_pos _,h'⟩

variable (n : ℕ) (b : Bool)

def path : ℕ → V → Port → Prop
  | 0, x, i => m.reached n x ∧ m.free x i ∧ G.side x i = b
  | t+1, x, i => ∃ y j, G.link x i y j ∧ m.sel y = some j ∧ ∃ k, path t y k

def moves (x : V) (i : Port) : Prop := ∃ t : Fin (n+1), m.path n b t.val x i

def change (x : V) : Prop := ∃ i, m.moves n b x i

theorem lcPath (t : ℕ) (i : Port) : IsLocallyConstant (fun x => m.path n b t x i) := by
  induction t generalizing i with
  | zero =>
    exact (m.lcReached n).comp₂ ((m.lcFree i).comp₂ (G.color i) fun p c => p ∧ c = b) And
  | succ t ih =>
    exact G.test i (fun y j => m.sel y = some j ∧ ∃ k, m.path n b t y k)
      fun j => m.lc.comp₂ (lcExists _ ih) (fun v p => v = some j ∧ p)

theorem path_depth {x i t} (h : m.path n b t x i) : t ≤ n ∧ m.reached (n-t) x := by
  induction t generalizing x i with
  | zero => exact ⟨Nat.zero_le _,h.1⟩
  | succ t ih =>
    obtain ⟨y,j,e,s,k,hk⟩ := h
    obtain ⟨ht,hr⟩ := ih hk
    have hp := m.prev (G.symm e) s hr
    rw [show n - (t+1) = n - t - 1 by omega]
    exact ⟨by omega,hp.2⟩

theorem push {x i y j} (e : G.link x i y j) (s : m.sel y = some j)
    (c : m.change n b y) : m.change n b x := by
  obtain ⟨k,t,hk⟩ := c
  have ht := (m.prev (G.symm e) s (m.path_depth n b hk).2).1
  exact ⟨i,⟨t.val+1,by omega⟩,y,j,e,s,k,hk⟩

theorem cases_move {x i} (h : m.moves n b x i) :
    (m.free x i ∧ G.side x i = b) ∨
    (∃ y j, G.link x i y j ∧ m.sel y = some j ∧ m.change n b y) := by
  obtain ⟨⟨_ | t,ht⟩,h⟩ := h
  · exact .inl h.2
  · obtain ⟨y,j,e,s,k,hk⟩ := h
    exact .inr ⟨y,j,e,s,k,⟨t,by omega⟩,hk⟩

def update (x : V) := (pick (m.moves n b x)).or (m.sel x)

theorem updated {x i} (h : m.update n b x = some i) :
    m.moves n b x i ∨ (¬m.change n b x ∧ m.sel x = some i) := by
  unfold update at h
  cases e : pick (m.moves n b x) with
  | none =>
    rw [e] at h
    exact .inr ⟨pick_none.mp e,h⟩
  | some k =>
    rw [e] at h
    have eq : some k = some i := h
    rw [eq] at e
    exact .inl (pick_some e)

theorem retain {x} (hc : ¬m.change n b x) : m.update n b x = m.sel x := by
  unfold update
  rw [pick_none.mpr hc]
  rfl

theorem drops {x i} (hc : m.change n b x) (s : m.sel x = some i) :
    m.update n b x ≠ some i := by
  intro u
  rcases m.cases_move n b ((m.updated n b u).resolve_right (fun v => v.1 hc)) with h|⟨y,j,e,t,_⟩
  · exact h.1.1 s
  · exact m.safe e s t

theorem no_conflict {x i y j} (e : G.link x i y j) (h : m.moves n b x i) :
    m.update n b y ≠ some j := by
  rcases m.cases_move n b h with ⟨⟨s,f⟩,c⟩ | ⟨z,k,ez,t,hc⟩
  · intro u
    rcases m.updated n b u with v | ⟨_,t⟩
    · rcases m.cases_move n b v with ⟨_,d⟩ | ⟨z,k,ez,t,_⟩
      · exact G.different e (c.trans d.symm)
      · obtain ⟨rfl,rfl⟩ := G.unique (G.symm e) ez
        exact s t
    · exact f ⟨y,j,e,t⟩
  · obtain ⟨rfl,rfl⟩ := G.unique e ez
    exact m.drops n b hc t

def augment : G.Matching where
  sel := m.update n b
  lc := (locallyConstant_pi (fun i => lcExists (fun x (t : Fin (n+1)) => m.path n b t.val x i)
    fun t => m.lcPath n b t.val i)).comp₂ m.lc fun p s => (pick p).or s
  safe := by
    intro x i y j e s t
    rcases m.updated n b s with a|⟨_,a⟩
    · exact m.no_conflict n b e a t
    rcases m.updated n b t with d|⟨_,d⟩
    · exact m.no_conflict n b (G.symm e) d s
    exact m.safe e a d

theorem before {x} (h : (m.augment n b).sel x = none) :
    m.sel x = none ∧ ¬m.change n b x := by
  change m.update n b x = none at h
  unfold update at h
  cases e : pick (m.moves n b x) with
  | none =>
    rw [e] at h
    exact ⟨h,pick_none.mp e⟩
  | some i => simp [e] at h

theorem stable (hc : m.clean n) {x d} (hd : d ≤ n) (h : (m.augment n b).reached d x) :
    m.reached d x ∧ ¬m.change n b x := by
  induction d generalizing x with
  | zero => exact m.before n b h
  | succ d ih =>
    obtain ⟨i,s,y,j,e,h⟩ := h
    obtain ⟨hr,hc'⟩ := ih (by omega) h
    rcases m.updated n b s with hm|⟨f,g⟩
    · exfalso
      rcases m.cases_move n b hm with ⟨hf,_⟩ | ⟨z,k,ez,_,hz⟩
      · refine hc d hd y hr j ⟨fun t => hf.2 ⟨y,j,e,t⟩,?_⟩
        rintro ⟨z,k,ez,hs⟩
        obtain ⟨rfl,rfl⟩ := G.unique (G.symm e) ez
        exact hf.1 hs
      · obtain ⟨rfl,rfl⟩ := G.unique e ez
        exact hc' hz
    · exact ⟨⟨i,g,y,j,e,hr⟩,f⟩

theorem preserved (hc : m.clean n) {x d i} (hd : d ≤ n)
    (h : (m.augment n b).reached d x) (hf : (m.augment n b).free x i) :
    m.reached d x ∧ m.free x i ∧ (d = n → G.side x i ≠ b) := by
  obtain ⟨hr,ns⟩ := m.stable n b hc hd h
  have f : m.free x i := by
    refine ⟨fun s => hf.1 ((m.retain n b ns).trans s),?_⟩
    rintro ⟨y,j,e,s⟩
    exact hf.2 ⟨y,j,e,(m.retain n b (fun c => ns (m.push n b e s c))).trans s⟩
  refine ⟨hr,f,?_⟩
  rintro rfl he
  exact ns ⟨i,⟨0,Nat.succ_pos _⟩,hr,f,he⟩

theorem next (hc : m.clean n) :
    ((m.augment n false).augment n true).clean (n+1) := by
  have h₀ : (m.augment n false).clean n := by
    intro d hd x hx i hi
    have t := m.preserved n false hc hd.le hx hi
    exact hc d hd x t.1 i t.2.1
  intro d hd x hx i hi
  have t := (m.augment n false).preserved n true h₀ (Nat.le_of_lt_succ hd) hx hi
  have u := m.preserved n false hc (Nat.le_of_lt_succ hd) t.1 t.2.1
  rcases (Nat.le_of_lt_succ hd).eq_or_lt with he|hlt
  · exact (Bool.dichotomy (G.side x i)).elim (u.2.2 he) (t.2.2 he)
  · exact hc d hlt x u.1 i u.2.1

theorem improve : ∃ a : G.Matching, a.clean n ∧ ∀ x, a.sel x = none → m.sel x = none := by
  induction n with
  | zero => exact ⟨m,fun d hd => (Nat.not_lt_zero d hd).elim,fun _ => id⟩
  | succ n ih =>
    obtain ⟨a,c,h⟩ := ih
    exact ⟨_,a.next n c,fun x s => h x (a.before n false
      ((a.augment n false).before n true s).1).1⟩

end Matching
end Graph
end Paper5.Amenable
