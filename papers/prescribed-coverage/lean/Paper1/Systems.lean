import Paper1.Tarski
import Mathlib.Tactic.DeriveCountable

/-!
# Paper 1: finite systems of set equations, and extensions (Section 9.1)

A system consists of finitely many equations between set expressions. The expressions are built from
constants and unknowns by Boolean operations and by translations with elements of the group.
-/

namespace Paper1

open Topology

/-- **Set expressions** (Section 9.1), with constants indexed by `K` and unknowns indexed by `N`. They
are built by Boolean operations and by translations with elements of the group. -/
inductive SetExpr (Γ K N : Type*)
  /-- A constant. -/
  | const (k : K)
  /-- An unknown. -/
  | unknown (n : N)
  /-- The empty set. -/
  | empty
  /-- The complement. -/
  | compl (e : SetExpr Γ K N)
  /-- The intersection. -/
  | inter (e f : SetExpr Γ K N)
  /-- The union. -/
  | union (e f : SetExpr Γ K N)
  /-- The translate by an element of the group. -/
  | move (g : Γ) (e : SetExpr Γ K N)
  deriving Countable

/-- **A finite system of equations** between set expressions. -/
abbrev System (Γ K N : Type*) := Finset (SetExpr Γ K N × SetExpr Γ K N)

variable {Γ K N K' N' Z Y : Type*}

namespace SetExpr

/-- The set named by an expression, for the constants `c` and the unknowns `P`. -/
def eval [SMul Γ Z] (c : K → Set Z) (P : N → Set Z) : SetExpr Γ K N → Set Z
  | const k => c k
  | unknown n => P n
  | empty => ∅
  | compl e => (eval c P e)ᶜ
  | inter e f => eval c P e ∩ eval c P f
  | union e f => eval c P e ∪ eval c P f
  | move g e => (fun z => g • z) '' eval c P e

/-- Rename the constants and the unknowns. -/
def map (f : K → K') (h : N → N') : SetExpr Γ K N → SetExpr Γ K' N'
  | const k => const (f k)
  | unknown n => unknown (h n)
  | empty => empty
  | compl e => compl (map f h e)
  | inter e e' => inter (map f h e) (map f h e')
  | union e e' => union (map f h e) (map f h e')
  | move g e => move g (map f h e)

theorem eval_map [SMul Γ Z] (f : K → K') (h : N → N') (c : K' → Set Z) (P : N' → Set Z)
    (e : SetExpr Γ K N) : (e.map f h).eval c P = e.eval (fun k => c (f k)) fun n => P (h n) := by
  induction e with
  | const _ => rfl
  | unknown _ => rfl
  | empty => rfl
  | compl _ ih => simp only [map, eval, ih]
  | inter _ _ ih ih' => simp only [map, eval, ih, ih']
  | union _ _ ih ih' => simp only [map, eval, ih, ih']
  | move _ _ ih => simp only [map, eval, ih]

/-- The union of a list of expressions. -/
def unionList : List (SetExpr Γ K N) → SetExpr Γ K N
  | [] => empty
  | e :: l => union e (unionList l)

theorem mem_eval_unionList [SMul Γ Z] {c : K → Set Z} {P : N → Set Z} {z : Z}
    {l : List (SetExpr Γ K N)} : z ∈ (unionList l).eval c P ↔ ∃ e ∈ l, z ∈ e.eval c P := by
  induction l with
  | nil => simp [unionList, eval]
  | cons e l ih => simp [unionList, eval, ih]

end SetExpr

/-- The sets `P` solve the system `𝓢` with the constants `c`. -/
def Solves [SMul Γ Z] (𝓢 : System Γ K N) (c : K → Set Z) (P : N → Set Z) : Prop :=
  ∀ q ∈ 𝓢, q.1.eval c P = q.2.eval c P

section Action

variable [Group Γ] [MulAction Γ Z] [MulAction Γ Y]

theorem mem_translate {g : Γ} {z : Z} {E : Set Z} : z ∈ (fun x => g • x) '' E ↔ g⁻¹ • z ∈ E :=
  ⟨fun ⟨x, hx, e⟩ => by rwa [← e, inv_smul_smul], fun h => ⟨_, h, smul_inv_smul g z⟩⟩

/-- Taking the preimage under an equivariant map commutes with all operations. -/
theorem SetExpr.preimage_eval {s : Z → Y} (hs : ∀ (g : Γ) z, s (g • z) = g • s z) (c : K → Set Y)
    (P : N → Set Y) (e : SetExpr Γ K N) :
    s ⁻¹' e.eval c P = e.eval (fun k => s ⁻¹' c k) fun n => s ⁻¹' P n := by
  induction e with
  | const _ => rfl
  | unknown _ => rfl
  | empty => rfl
  | compl _ ih => simp only [eval, Set.preimage_compl, ih]
  | inter _ _ ih ih' => simp only [eval, Set.preimage_inter, ih, ih']
  | union _ _ ih ih' => simp only [eval, Set.preimage_union, ih, ih']
  | move g e ih =>
    ext z
    rw [Set.mem_preimage, eval, eval, mem_translate, mem_translate, ← hs, ← ih, Set.mem_preimage]

/-- A solution pulls back along an equivariant map. -/
theorem Solves.preimage {s : Z → Y} (hs : ∀ (g : Γ) z, s (g • z) = g • s z) {𝓢 : System Γ K N}
    {c : K → Set Y} {P : N → Set Y} (h : Solves 𝓢 c P) :
    Solves 𝓢 (fun k => s ⁻¹' c k) fun n => s ⁻¹' P n := fun q hq => by
  rw [← SetExpr.preimage_eval hs, ← SetExpr.preimage_eval hs, h q hq]

variable [TopologicalSpace Z] [ContinuousConstSMul Γ Z] [TopologicalSpace Y]
  [ContinuousConstSMul Γ Y]

theorem isClopen_translate (g : Γ) {E : Set Z} (hE : IsClopen E) :
    IsClopen ((fun z => g • z) '' E) :=
  ⟨(Homeomorph.smul g).isClosedMap E hE.1, (Homeomorph.smul g).isOpenMap E hE.2⟩

/-- Expressions in clopen sets name clopen sets. -/
theorem SetExpr.isClopen_eval {c : K → Set Z} {P : N → Set Z} (hc : ∀ k, IsClopen (c k))
    (hP : ∀ n, IsClopen (P n)) (e : SetExpr Γ K N) : IsClopen (e.eval c P) := by
  induction e with
  | const k => exact hc k
  | unknown n => exact hP n
  | empty => exact isClopen_empty
  | compl _ ih => exact ih.compl
  | inter _ _ ih ih' => exact ih.inter ih'
  | union _ _ ih ih' => exact ih.union ih'
  | move g _ ih => exact isClopen_translate g ih

omit [MulAction Γ Z] [MulAction Γ Y] [TopologicalSpace Z] [ContinuousConstSMul Γ Z]
  [ContinuousConstSMul Γ Y] [Group Γ] in
/-- Two clopen sets are equal if they agree on a dense set. -/
theorem clopen_ext_of_dense {s : Z → Y} (hs : DenseRange s) {A B : Set Y} (hA : IsClopen A)
    (hB : IsClopen B) (h : s ⁻¹' A = s ⁻¹' B) : A = B := by
  have key : ∀ {A B : Set Y}, IsClopen A → IsClopen B → s ⁻¹' A = s ⁻¹' B → A ⊆ B := by
    intro A B hA hB h y hy
    by_contra hyB
    obtain ⟨z, hz⟩ := hs.exists_mem_open (hA.2.inter hB.compl.2) ⟨y, hy, hyB⟩
    have h1 : z ∈ s ⁻¹' B := by
      rw [← h]
      exact hz.1
    exact hz.2 h1
  exact Set.Subset.antisymm (key hA hB h) (key hB hA h.symm)

omit [TopologicalSpace Z] [ContinuousConstSMul Γ Z] in
/-- Clopen sets solve a system if they solve it on a dense set. -/
theorem Solves.of_dense {s : Z → Y} (hs : ∀ (g : Γ) z, s (g • z) = g • s z) (hd : DenseRange s)
    {𝓢 : System Γ K N} {c : K → Set Y} {P : N → Set Y} (hc : ∀ k, IsClopen (c k))
    (hP : ∀ n, IsClopen (P n)) (h : Solves 𝓢 (fun k => s ⁻¹' c k) fun n => s ⁻¹' P n) :
    Solves 𝓢 c P := fun q hq => by
  refine clopen_ext_of_dense hd (SetExpr.isClopen_eval hc hP _) (SetExpr.isClopen_eval hc hP _) ?_
  rw [SetExpr.preimage_eval hs, SetExpr.preimage_eval hs]
  exact h q hq

/-! ### Extensions -/

/-- **Extensions** (Section 9.1): continuous equivariant surjections. -/
structure IsExtension (Γ : Type*) {Y X : Type*} [SMul Γ Y] [SMul Γ X] [TopologicalSpace Y]
    [TopologicalSpace X] (π : Y → X) : Prop where
  continuous : Continuous π
  surjective : Function.Surjective π
  map_smul : ∀ (g : Γ) y, π (g • y) = g • π y

end Action

open Classical in
/-- Rename the constants and the unknowns of a system. -/
noncomputable def System.map (f : K → K') (h : N → N') (𝓢 : System Γ K N) : System Γ K' N' :=
  𝓢.image fun q => (q.1.map f h, q.2.map f h)

theorem solves_map [SMul Γ Z] {f : K → K'} {h : N → N'} {𝓢 : System Γ K N} {c : K' → Set Z}
    {P : N' → Set Z} :
    Solves (𝓢.map f h) c P ↔ Solves 𝓢 (fun k => c (f k)) fun n => P (h n) := by
  classical
  constructor
  · intro h1 q hq
    have h2 := h1 _ (Finset.mem_image_of_mem _ hq)
    rwa [SetExpr.eval_map, SetExpr.eval_map] at h2
  · intro h1 q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq
    rw [SetExpr.eval_map, SetExpr.eval_map]
    exact h1 r hr

end Paper1
