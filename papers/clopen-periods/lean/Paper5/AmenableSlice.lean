import Paper5.AmenablePaths

/-!
# Orienting a finite slice of the port graph

For a finite graph choose a maximal union of components on which every
edge can be charged to one incident vertex, no vertex paying twice.
After sufficiently many rounds of augmentation, any still unmatched
vertex must belong to this union on every finite lift of the graph.
-/

noncomputable section
namespace Paper5.Amenable
open Classical

variable {W : Type*}

abbrev Table (W : Type*) := W → Port → W → Port → Prop

def orientable (R : Table W) (U : Set W) : Prop :=
  ∃ p : W → Option Port, ∀ x i y j, R x i y j →
    (x ∈ U ↔ y ∈ U) ∧ (x ∈ U → p x = some i ∨ p y = some j)

theorem orientable_union {R : Table W} {U T : Set W} (h : orientable R U)
    (ht : orientable R T) : orientable R (U ∪ T) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := ht
  refine ⟨fun x => if x ∈ U then p x else q x, fun x i y j e => ?_⟩
  obtain ⟨a,b⟩ := hp x i y j e
  obtain ⟨c,d⟩ := hq x i y j e
  refine ⟨or_congr a c, fun hx => ?_⟩
  dsimp only
  by_cases hu : x ∈ U
  · rw [ite_eq_left hu, ite_eq_left (a.mp hu)]
    exact b hu
  · rw [ite_eq_right hu, ite_eq_right (mt a.mpr hu)]
    exact d (hx.resolve_left hu)

variable [Finite W]

theorem exists_policy (R : Table W) :
    ∃ p : W → Option Port, ∀ (U : Set W), orientable R U →
      ∀ x i y j, R x i y j → x ∈ U → p x = some i ∨ p y = some j := by
  let S := {U | orientable R U}
  have h : (∅ : Set W) ∈ S := ⟨fun _ => none, by simp⟩
  obtain ⟨T,hT,hm⟩ := (Set.toFinite S).exists_maximal ⟨_, h⟩
  obtain ⟨p,hp⟩ := (show orientable R T from hT)
  refine ⟨p,fun U hu x i y j e hx => (hp x i y j e).2 ?_⟩
  have sub : T ∪ U ≤ T := hm (orientable_union hT hu) Set.subset_union_left
  exact sub (Or.inr hx)

def policy (R : Table W) : W → Option Port := (exists_policy R).choose

def depth (W : Type*) [Finite W] := Nat.card (Set W) + 1

variable {V : Type*} [TopologicalSpace V] {G : Graph V}

theorem charge_of_root (R : Table W) (symm : ∀ x i y j, R x i y j → R y j x i)
    (π : W → V) (lift : ∀ x i y j, R x i y j → G.link (π x) i (π y) j)
    (m : G.Matching) (hc : m.clean (depth W)) {x i y j} (e : R x i y j)
    (root : m.sel (π x) = none) :
    policy R x = some i ∨ policy R y = some j := by
  let U (n : ℕ) := {v : W | ∃ k ≤ n, m.reached k (π v)}
  have mono : Monotone U := by
    rintro a b hab v ⟨k,hk,h⟩
    exact ⟨k,hk.trans hab,h⟩
  have ex : ∃ n < depth W, U (n+1) ⊆ U n := by
    by_contra! h
    have inj : Function.Injective (fun t : Fin (depth W) => U t.val) := by
      intro a b he
      apply Fin.ext
      rcases lt_trichotomy a.val b.val with l|l|l
      · exact (h a.val a.isLt ((mono l).trans (le_of_eq he.symm))).elim
      · exact l
      · exact (h b.val b.isLt ((mono l).trans (le_of_eq he))).elim
    have := Nat.card_le_card_of_injective _ inj
    rw [Nat.card_fin,depth] at this
    omega
  obtain ⟨n,hn,he⟩ := ex
  have claim (v : W) (a : Port) (w : W) (b : Port) (f : R v a w b) (hv : v ∈ U n) :
      w ∈ U n ∧ (m.sel (π v) = some a ∨ m.sel (π w) = some b) := by
    obtain ⟨k,hk,hr⟩ := hv
    have link := lift v a w b f
    by_cases s : m.sel (π v) = some a
    · exact ⟨⟨k-1, by omega, (m.prev link s hr).2⟩,.inl s⟩
    have h : ∃ z p, G.link (π v) a z p ∧ m.sel z = some p :=
      by_contra fun hh => hc k (by omega) (π v) hr a ⟨s,hh⟩
    obtain ⟨z,p,hz,hs⟩ := h
    obtain ⟨h₁,h₂⟩ := G.unique hz link
    subst z p
    exact ⟨he ⟨k+1, by omega, b,hs,π v,a,G.symm link,hr⟩,.inr hs⟩
  apply (exists_policy R).choose_spec (U n) _ x i y j e ⟨0,Nat.zero_le _,root⟩
  exact ⟨fun v => m.sel (π v),fun v a w b f =>
    ⟨⟨fun h => (claim v a w b f h).1,fun h => (claim w b v a (symm v a w b f) h).1⟩,
      fun h => (claim v a w b f h).2⟩⟩

end Paper5.Amenable
