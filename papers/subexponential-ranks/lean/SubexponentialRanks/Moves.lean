import SubexponentialRanks.Statements

/-! # §§1 and 7. Components, the two moves and the original group setting -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks
open Removal
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {R : X → X → Prop}

/-- Every subset of a component is countable and Borel. -/
theorem component (G : LocallyFinite R) (F : LocallyFinite (flip R)) (x : X) :
    {y | Relation.ReflTransGen (Adj R) x y}.Countable := by
  obtain ⟨a⟩ := names G F
  apply (countable_range (fun u => a.pt u x)).mono
  intro y e
  change Relation.ReflTransGen (Adj R) x y at e
  induction e with
  | refl => exact ⟨[],a.root x⟩
  | tail _ e ih =>
    obtain ⟨u,rfl⟩ := ih
    rcases e with e|e
    · exact a.hit u x _ (true,0) e
    exact a.hit u x _ (false,0) e

theorem domain_borel (G : LocallyFinite R) (F : LocallyFinite (flip R))
    {A : Set X} (a : A.Nonempty) (c : InOneComponent R A) : MeasurableSet A := by
  obtain ⟨x,t⟩ := a
  exact ((component G F x).mono (fun _ z => c x t _ z)).measurableSet

/-- A rank deadline can always be chosen to work simultaneously at a vertex. -/
theorem common_deadline (G : LocallyFinite R) {u} (h : Ranks R u) :
    ∃ w : X → ℕ, Measurable w ∧ ∀ x n, w x ≤ n → ∀ y, R x y → u n x < u n y :=
  deadline G (fun i x y => u i x < u i y) (fun i => (measurableSet_lt
    ((h.1 i).comp measurable_fst) ((h.1 i).comp measurable_snd)).mem) h.2.2

namespace Moves

variable {H : Type} [Group H] [MulAction H X] {t a : H}

def edges (t a : H) (x y : X) := y = t • x ∨ y = (t*a) • x

omit [StandardBorelSpace X] [MeasurableSpace X] in
theorem positive (h : H →* Multiplicative ℤ)
    (ht : (h t).toAdd = 1) (ha : (h a).toAdd = 0) {x y : X}
    (e : Relation.TransGen (edges t a) x y) :
    ∃ g : H, g • x = y ∧ 0 < (h g).toAdd := by
  have k {u v : X} (p : edges t a u v) : ∃ g : H, g • u = v ∧ (h g).toAdd = 1 := by
    rcases p with rfl|rfl
    · exact ⟨t,rfl,ht⟩
    exact ⟨t*a,rfl,by simp [ht,ha]⟩
  induction e with
  | single b =>
    obtain ⟨g,l,r⟩ := k b
    exact ⟨g,l,by omega⟩
  | tail _ b ih =>
    obtain ⟨g,l,r⟩ := k b
    obtain ⟨u,v,z⟩ := ih
    exact ⟨g*u,by rw [mul_smul,v,l],by simp [r]; omega⟩

omit [StandardBorelSpace X] [MeasurableSpace X] in
theorem orbit (gen : Subgroup.closure ({t,a} : Set H) = ⊤) (x y : X) :
    Relation.ReflTransGen (Adj (edges t a)) x y ↔ ∃ g : H, g • x = y := by
  let R : X → X → Prop := edges t a
  constructor
  · intro e
    induction e with
    | refl => exact ⟨1,one_smul _ _⟩
    | tail _ e ih =>
      obtain ⟨g,rfl⟩ := ih
      rcases e with (rfl|rfl)|(e|e)
      · exact ⟨t*g,mul_smul ..⟩
      · exact ⟨(t*a)*g,mul_smul ..⟩
      · exact ⟨t⁻¹*g,by rw [mul_smul,e,inv_smul_smul]⟩
      exact ⟨(t*a)⁻¹*g,by rw [mul_smul,e,inv_smul_smul]⟩
  rintro ⟨g,rfl⟩
  have s : g ∈ Subgroup.closure ({t,a} : Set H) := by rw [gen]; trivial
  have : Std.Symm (Adj R) := ⟨fun _ _ e => e.symm⟩
  suffices ∀ u : X, Relation.ReflTransGen (Adj R) u (g • u) from this x
  induction s using Subgroup.closure_induction with
  | mem k e =>
    intro u
    rcases e with e|e
    · rw [e]
      exact .single (.inl (.inl rfl))
    have d : k = a := e
    rw [d]
    exact (Relation.ReflTransGen.single (show Adj R u ((t*a) • u) from .inl (.inr rfl))).tail
      (.inr (.inl (mul_smul ..)))
  | one => intro u; rw [one_smul]
  | mul v b _ _ ih j => intro u; rw [mul_smul]; exact (j u).trans (ih _)
  | inv v _ ih =>
    intro u
    have e := ih (v⁻¹ • u)
    rw [smul_inv_smul] at e
    exact Relation.ReflTransGen.stdSymm.symm _ _ e

theorem graph (t a : H) (m : ∀ g : H, Measurable fun x : X => g • x) :
    LocallyFinite (X := X) (edges t a) ∧ LocallyFinite (X := X) (flip (edges t a)) ∧
    ∀ x : X, {y | edges t a x y}.ncard ≤ 2 ∧ {y | edges t a y x}.ncard ≤ 2 := by
  have b : Measurable fun z : X × X => edges t a z.1 z.2 :=
    (measurable_snd.eq ((m _).comp measurable_fst)).or
      (measurable_snd.eq ((m _).comp measurable_fst))
  have l (x : X) : {y | edges t a x y} = {t • x,(t*a) • x} := rfl
  have r (x : X) : {y | edges t a y x} = {t⁻¹ • x,(t*a)⁻¹ • x} := by
    ext y
    simp only [mem_ofPred_eq,edges,mem_insert_iff,mem_singleton_iff,eq_inv_smul_iff,eq_comm]
  have k (x y : X) : ({x,y} : Set X).ncard ≤ 2 := by
    by_cases h : x = y
    · simp [h]
    exact (ncard_pair h).le
  exact ⟨⟨b,fun x => by rw [l]; exact (finite_singleton _).insert _⟩,
    ⟨b.comp measurable_swap,fun x => by change {y | edges t a y x}.Finite; rw [r]; exact (finite_singleton _).insert _⟩,
    fun x => by rw [l,r]; exact ⟨k _ _,k _ _⟩⟩

/-- Corollary 9 specialized to the movement pair t and ta. -/
theorem ranks (h : H →* Multiplicative ℤ)
    (ht : (h t).toAdd = 1) (ha : (h a).toAdd = 0)
    (m : ∀ g : H, Measurable fun x : X => g • x)
    (stab : ∀ (g : H) (x : X), g • x = x → (h g).toAdd = 0)
    (w : ℕ → X → ℕ) (mw : ∀ i, Measurable (w i))
    (test : ∀ x : X, t • x ≠ (t*a) • x →
      (∃ j, firstMove (edges t a) (w j) x (t • x)) ∨
        ∃ j, firstMove (edges t a) (w j) x ((t*a) • x)) :
    ∃ u, Ranks (edges (X := X) t a) u := by
  obtain ⟨G,F,_⟩ := graph t a m
  refine corollary9 G F ?_ w mw ?_
  · intro x e
    obtain ⟨g,b,k⟩ := positive h ht ha e
    exact k.ne' (stab g x b)
  rintro x y z (rfl|rfl) (rfl|rfl) n
  · exact (n rfl).elim
  · exact test x n
  · exact (test x n.symm).symm
  exact (n rfl).elim

end Moves
end SubexponentialRanks
