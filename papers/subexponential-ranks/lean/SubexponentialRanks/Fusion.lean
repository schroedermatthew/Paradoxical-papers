import SubexponentialRanks.Layers
import Mathlib.SetTheory.Cardinal.Regular

/-! # §§5.1–2. Countable boundedness via finite obligations

A condition requires finitely many facts at arbitrarily late countable stages.
Solve one request at a time, preserving this invariant and deciding one new
coordinate of a Baire space code. A limit therefore satisfies every request. -/

open Set Filter Ordinal
open scoped Classical Topology
noncomputable section
namespace SubexponentialRanks
namespace Removal

variable {X J : Type} [Countable J]
abbrev O := Ordinal.{0}

theorem next_lt {i : O} (h : i < ω₁) : i + 1 < ω₁ := by
  rw [← Cardinal.ord_aleph] at h ⊢
  exact (Cardinal.isSuccLimit_ord (le_of_lt Cardinal.aleph0_lt_aleph_one)).add_one_lt h

theorem uniform {D : Type} [Countable D] (P : D → O → Prop)
    (down : ∀ d i j, i ≤ j → P d j → P d i)
    (st : ∀ i, i < ω₁ → ∃ d, P d i) : ∃ d, ∀ i, i < ω₁ → P d i := by
  by_contra! no
  choose a b c using no
  obtain ⟨d,h⟩ := st _ (iSup_lt_omega_one b)
  exact c d (down d _ _ (Ordinal.le_iSup a d) h)

def Model (r : J → ℕ → Finset J → X → Prop) (j : J) :=
  ∃ x S, j ∈ (S : Set J) ∧ ∀ a ∈ S, ∀ n, ∃ U, r a n U x ∧ ∀ y ∈ U, y ∈ S

def Progress (r : J → ℕ → Finset J → X → Prop) (j : J)
    (P : O → X → J → Prop) :=
  (∀ i, i < ω₁ → ∃ x, P i x j) ∧
  (∀ i k, i ≤ k → ∀ x a, P k x a → P i x a) ∧
  (∀ i, i < ω₁ → ∀ x a, P (i+1) x a → ∀ n, ∃ U, r a n U x ∧ ∀ y ∈ U, P i x y)

abbrev B := ℕ → ℕ
variable {r : J → ℕ → Finset J → B → Prop} {j : J} {P : O → B → J → Prop}

def Rich (P : O → B → J → Prop) (w : Finset J × Set B) :=
  ∀ i, i < ω₁ → ∃ x ∈ w.2, ∀ a ∈ w.1, P i x a

theorem step (h : Progress r j P) (m : ℕ) (a : J) (n : ℕ)
    (w : Finset J × Set B) (hw : Rich P w) :
    ∃ v : Finset J × Set B, Rich P v ∧ w.1 ⊆ v.1 ∧ v.2 ⊆ w.2 ∧
      (∀ x ∈ v.2, ∀ y ∈ v.2, x m = y m) ∧
      (a ∈ w.1 → ∃ U, U ⊆ v.1 ∧ v.2 ⊆ {x | r a n U x}) := by
  let part (d : Finset J × ℕ) : Set B :=
    {x | x ∈ w.2 ∧ x m = d.2 ∧ (a ∈ w.1 → r a n d.1 x)}
  let Q (d : Finset J × ℕ) (i) := ∃ x ∈ part d, ∀ b ∈ w.1 ∪ d.1, P i x b
  have ok (i) (e : i < ω₁) : ∃ d, Q d i := by
    obtain ⟨x,hx,k⟩ := hw _ (next_lt e)
    have t : ∃ U, (a ∈ w.1 → r a n U x) ∧ ∀ b ∈ U, P i x b := by
      by_cases l : a ∈ w.1
      · obtain ⟨U,u,v⟩ := h.2.2 i e x a (k a l) n
        exact ⟨U,fun _ => u,v⟩
      exact ⟨∅,fun z => (l z).elim,by simp⟩
    obtain ⟨U,u,v⟩ := t
    exact ⟨(U,x m),x,⟨hx,rfl,u⟩,fun b hb => (Finset.mem_union.mp hb).elim
      (fun z => h.2.1 _ _ (by simp) _ _ (k b z)) (v b)⟩
  obtain ⟨d,hd⟩ := uniform Q (fun d i k e ⟨x,u,v⟩ =>
    ⟨x,u,fun b hb => h.2.1 _ _ e _ _ (v b hb)⟩) ok
  exact ⟨(w.1 ∪ d.1,part d),hd,Finset.subset_union_left,fun _ t => t.1,
    fun x hx y hy => hx.2.1.trans hy.2.1.symm,
    fun t => ⟨d.1,Finset.subset_union_right,fun _ e => e.2.2 t⟩⟩

theorem fuse (h : Progress r j P) (c : ∀ a n U, IsClosed {x | r a n U x}) :
    Model r j := by
  let W := {w // Rich P w}
  have : Nonempty J := ⟨j⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (J × ℕ)
  let b (m : ℕ) := f m.unpair.1
  let T (m : ℕ) (w : W) := step h m (b m).1 (b m).2 w.val w.prop
  let init : W := ⟨({j},univ),fun i e => by
    obtain ⟨x,p⟩ := h.1 i e
    exact ⟨x,trivial,by simpa⟩⟩
  let z : ℕ → W := Nat.rec init fun m w => ⟨(T m w).choose,(T m w).choose_spec.1⟩
  let U m := (z m).val.1
  let A m := (z m).val.2
  have up : Monotone U := monotone_nat_of_le_succ fun m => (T m (z m)).choose_spec.2.1
  have dn : Antitone A := antitone_nat_of_succ_le fun m => (T m (z m)).choose_spec.2.2.1
  have ne (m) : (A m).Nonempty := by
    obtain ⟨x,hx,_⟩ := (z m).prop 0 (lt_of_le_of_lt (by simp) omega0_lt_omega_one)
    exact ⟨x,hx⟩
  choose x hx using ne
  let y m := x (m+1) m
  have cv : Tendsto x atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro m
    apply tendsto_const_nhds.congr'
    exact (eventually_ge_atTop (m+1)).mono fun k hk =>
      (T m (z m)).choose_spec.2.2.2.1 (x (m+1)) (hx (m+1)) (x k) (dn hk (hx k))
  refine ⟨y,{a | ∃ m, a ∈ U m},⟨0,Finset.mem_singleton_self _⟩,?_⟩
  rintro a ⟨m,hm⟩ n
  obtain ⟨k,hk⟩ := hf (a,n)
  let t := Nat.pair k m
  have e : b t = (a,n) := by simp [b,t,hk]
  have hh : (b t).1 ∈ U t → ∃ V, V ⊆ U (t+1) ∧ A (t+1) ⊆ {x | r (b t).1 (b t).2 V x} := (T t (z t)).choose_spec.2.2.2.2
  rw [e] at hh
  obtain ⟨V,l,p⟩ := hh (up (Nat.right_le_pair k m) hm)
  exact ⟨V,(c _ _ _).mem_of_tendsto cv ((eventually_ge_atTop (t+1)).mono
    fun i hi => p (dn hi (hx i))),fun q hq => ⟨t+1,l hq⟩⟩

theorem bounded [MeasurableSpace X] [StandardBorelSpace X]
    {q : J → ℕ → Finset J → X → Prop} {F : O → X → J → Prop}
    (m : ∀ a n U, Measurable (q a n U)) (h : Progress q j F) : Model q j := by
  obtain ⟨t,b,g⟩ := StandardBorelSpace.polish (α := X)
  let C := J × ℕ × Finset J
  let f (x : X) (z : C) : ℕ := if q z.1 z.2.1 z.2.2 x then 1 else 0
  have mf : Measurable f := Measurable.of_eval fun z =>
    Measurable.ite (m _ _ _).setOf measurable_const measurable_const
  obtain ⟨t',_,c,g'⟩ := mf.exists_continuous
  have : Nonempty X := ⟨(h.1 0 (lt_of_le_of_lt (by simp) omega0_lt_omega_one)).choose⟩
  obtain ⟨u,d,s⟩ := @PolishSpace.exists_nat_nat_continuous_surjective X t' g' _
  let R a n U := (q a n U) ∘ u
  have hx : Progress R j (fun i y => F i (u y)) := by
    refine ⟨?_,fun i k e y => h.2.1 i k e (u y),fun i e y => h.2.2 i e (u y)⟩
    intro i e
    obtain ⟨x,hx⟩ := h.1 i e
    obtain ⟨y,rfl⟩ := s x
    exact ⟨y,hx⟩
  have cl a n U : IsClosed {x | R a n U x} := by
    have l := (continuous_apply (a,n,U)).comp (c.comp d)
    simpa [R,f,Function.comp_def] using isClosed_eq l (continuous_const (y := (1:ℕ)))
  obtain ⟨y,S,e,a⟩ := fuse hx cl
  exact ⟨u y,S,e,a⟩

#print axioms bounded

end Removal
end SubexponentialRanks
