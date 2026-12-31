import Paper9.StabilizerChoose

/-! §8.4. Simulation at a finite time. A transition must strictly
increase the state in an irreflexive transitive relation and lead
to a present state. The number of present successors therefore
gives a termination measure, even off the intended stabilizer strata. -/

open Filter Topology Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed

structure Machine (G X S : Type) [Group G] [TopologicalSpace X] [MulAction G X]
    [PartialOrder S] extends Tests S X, Moves S where
  root : S
  bottom : ∀ x, root ≤ label x
  c : S → S
  a : S → G
  start : c root = root
  canon : ∀ K, c (c K) = c K
  same : ∀ (g : G) x, c (label (g • x)) = c (label x)
  shift : ∀ K x, label (a K • x) = jump K (label x)
  encloses : ∀ K W, K ≤ W → c K ≤ jump K W
  stops : ∀ K, jump K K = c K
  ahead : S → S → Prop
  trans : ∀ {H K J}, ahead H K → ahead K J → ahead H J
  irrefl : ∀ H, ¬ahead H H
  increases : ∀ {H K}, H < K → ahead H (c K)
  s : S → ℕ → X → X
  cont : ∀ H n, Continuous (s H n)
  bounded : ∀ H n, Bounded G (s H n)
  agree : ∀ H x y, label x = H → label y = H → Orbit G x y →
    ∀ᶠ n in atTop, s H n x = s H n y
  freeze : ∀ H x, H < label x →
    ∃ z, Orbit G x z ∧ H < label z ∧ label z ∈ post H (label x) ∧
      ∀ᶠ n in atTop, s H n x = z

variable {G X S : Type} [Group G] [TopologicalSpace X] [MulAction G X]

omit [TopologicalSpace X] in
theorem Bounded.comp {f g : X → X} (hf : Bounded G f) (hg : Bounded G g) :
    Bounded G (fun x => f (g x)) := by
  obtain ⟨D,d⟩ := hf
  obtain ⟨E,e⟩ := hg
  refine ⟨D*E,fun x => ?_⟩
  obtain ⟨u,hu,eu⟩ := e x
  obtain ⟨v,hv,ev⟩ := d (g x)
  exact ⟨v*u,mem_mul.mpr ⟨_,hv,_,hu,rfl⟩,by rw [mul_smul,eu,ev]⟩

omit [TopologicalSpace X] in
theorem Bounded.branch (F : Finset S) (k : X → S) (b : S → X → X)
    (hb : ∀ i ∈ F, Bounded G (b i)) :
    Bounded G (fun x => if k x ∈ F then b (k x) x else x) := by
  choose D h using hb
  refine ⟨insert 1 (F.attach.biUnion fun i => D i i.property),fun x => ?_⟩
  by_cases e : k x ∈ F
  · obtain ⟨g,hg,eg⟩ := h _ e x
    exact ⟨g,mem_insert_of_mem (mem_biUnion.mpr ⟨⟨_,e⟩,mem_attach _ _,hg⟩),by simp only [ite_eq_left e,eg]⟩
  exact ⟨1,mem_insert_self ..,by simp only [ite_eq_right e,one_smul]⟩

theorem cont_branch (F : Finset S) (k : X → S) (hk : LC k) (b : S → X → X)
    (hb : ∀ i ∈ F, Continuous (b i)) :
    Continuous (fun x => if k x ∈ F then b (k x) x else x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases e : k x ∈ F
  · apply (hb _ e).continuousAt.congr_of_eventuallyEq
    filter_upwards [hk x] with y hy
    rw [hy,ite_eq_left e]
  apply continuousAt_id.congr_of_eventuallyEq
  filter_upwards [hk x] with y hy
  rw [hy,ite_eq_right e]
  rfl

namespace Machine
variable [PartialOrder S] [Countable S] (p : Machine G X S)

def higher (n : ℕ) (H : S) : Finset S := (seg n).filter (p.ahead H)

def allowed (n : ℕ) (H : S) : Finset S := (seg n).filter fun K => H < K ∧ p.c K ∈ seg n

theorem fewer {n : ℕ} {H K : S} (h : K ∈ p.allowed n H) :
    (p.higher n (p.c K)).card < (p.higher n H).card := by
  have a := p.increases (mem_filter.mp h).2.1
  apply card_lt_card
  constructor
  · intro L e
    obtain ⟨b,c⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨b,p.trans a c⟩
  · intro e
    exact p.irrefl _ (mem_filter.mp (e (mem_filter.mpr ⟨(mem_filter.mp h).2.2,a⟩))).2

def pick (n : ℕ) (H : S) := p.decision (p.priority H) n H

def run (n : ℕ) (H : S) (x : X) : X :=
  let z := p.s H n x
  let K := p.pick n H z
  if _h : K ∈ p.allowed n H then run n (p.c K) (p.a K • z) else z
termination_by (p.higher n H).card
decreasing_by exact p.fewer _h

theorem factors (H : S) (n : ℕ) (x y : X) (e : p.s H n x = p.s H n y) :
    p.run n H x = p.run n H y := by rw [run,run,e]

theorem good [ContinuousConstSMul G X] (n : ℕ) (H : S) :
    Continuous (p.run n H) ∧ Bounded G (p.run n H) := by
  suffices ∀ k, ∀ J, (p.higher n J).card = k →
      Continuous (p.run n J) ∧ Bounded G (p.run n J) from this _ _ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rintro J rfl
    let b := fun (K : S) (z : X) => p.run n (p.c K) (p.a K • z)
    have eq : p.run n J = fun x =>
        (fun z => if p.pick n J z ∈ p.allowed n J then b (p.pick n J z) z else z) (p.s J n x) := by
      funext x
      rw [run]
      simp only [b,dite_eq_ite]
    have a (K : S) (hk : K ∈ p.allowed n J) := ih _ (p.fewer hk) _ rfl
    rw [eq]
    constructor
    · exact (cont_branch _ _ (p.decision_lc _ _ _) b fun K hk =>
        (a K hk).1.comp (continuous_const_smul _)).comp (p.cont J n)
    · exact (Bounded.branch _ _ b fun K hk =>
        (a K hk).2.comp ⟨{p.a K},fun x => ⟨_,mem_singleton_self _,rfl⟩⟩).comp (p.bounded J n)

end Machine
end Paper9.Embed
