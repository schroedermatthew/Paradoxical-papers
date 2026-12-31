import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.InductiveDimension.Functions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Paper7.RecurrentSchedule
import Paper7.RecurrentExtend

/-! # Paper 7 §§5.1–5.2. Stage projection and the compact inverse limit

The ambient alphabet is countable. At each coordinate the actual
possibilities form a finite set. Compactness of their product lets us
extend any stage witness on its entire older component, not just on a
specified finite portion of that component.
-/

noncomputable section
open Set Function Classical TopologicalSpace
namespace Paper7.Recurrent
variable {n j : ℕ} {p : Plan}

theorem extend_one (hn : 2 ≤ n) {x : Raw} (h : Through n (plan n) j x) :
    ∃ y, Agrees j (plan n j).start y x ∧ Through n (plan n) (j+1) y := by
  by_cases pos : 0 < j
  · have ht : Through n (plan n) j (plan n j).witness := by
      rw [witness_eq _ _ pos]
      exact chosen _ ⟨x,h⟩
    obtain ⟨y,e,hy,a⟩ := extend pos h (previous n j) (older n j) ht
      (le_trans (by decide : 2 ≤ 3) (width n j pos))
    refine ⟨y,e,fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · exact hy i lt
    · exact a
  · obtain rfl := Nat.eq_zero_of_not_pos pos
    obtain ⟨y,hy⟩ := Base.nonempty hn
    refine ⟨y,fun _ _ _ h => (Nat.not_lt_zero _ h).elim,fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rwa [plan_zero]

theorem extend_many (hn : 2 ≤ n) {x : Raw} (h : Through n (plan n) j x)
    {k : ℕ} (le : j ≤ k) :
    ∃ y, Agrees j (plan n j).start y x ∧ Through n (plan n) k y := by
  induction k,le using Nat.le_induction with
  | base => exact ⟨x,fun _ _ _ _ => rfl,h⟩
  | succ k le ih =>
    obtain ⟨y,a,b⟩ := ih
    obtain ⟨z,e,hz⟩ := extend_one hn b
    refine ⟨z,?_,hz⟩
    intro w hw i hi
    exact (e w (fun s hs => (hw s hs).trans_le ((start_strict n).monotone le))
      i (hi.trans_le le)).trans (a w hw i hi)

theorem isClosed_legal (n i : ℕ) (r : Rule) : IsClosed {z : Raw | Legal n i r z} := by
  have localOne (a : Γ × ℕ) (test : Star → Prop) :
      IsClosed {z : Raw | test (z a)} :=
    (isClosed_discrete {s | test s}).preimage (continuous_apply a)
  have localTwo (a b : Γ × ℕ) (test : Star × Star → Prop) :
      IsClosed {z : Raw | test (z a,z b)} :=
    (isClosed_discrete {s | test s}).preimage
      ((continuous_apply a).prodMk (continuous_apply b))
  have eq : {z : Raw | Legal n i r z} =
      {z | ∀ v, counts n i (z (v,i))} ∩ {z | ∀ v, fits r (z (v,i))} ∩
      {z | ∀ v a, a ∈ (z (v,i)).out → rev a ∉ (z (v,i)).inc} ∩
      {z | ∀ v a, a ∈ (z (v,i)).out ↔ a ∈ (z (v * edge a,i)).inc} ∩
      {z | ∀ v a, a ∈ r.patch → 0 < i → (z (v,i)).inc.Nonempty →
        z (v * FreeGroup.mk a.1,a.2) = r.witness (FreeGroup.mk a.1,a.2)} := by
    ext z
    constructor
    · intro h
      exact ⟨⟨⟨⟨h.sizes,h.valid⟩,h.sep⟩,h.linked⟩,fun v a ha pos inc =>
        h.landing v pos inc a ha⟩
    · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
      exact ⟨a,b,c,d,fun v pos inc u hu => e v u hu pos inc⟩
  rw [eq]
  simp only [ofPred_forall]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
  · exact isClosed_iInter fun v => localOne (v,i) (counts n i)
  · exact isClosed_iInter fun v => localOne (v,i) (fits r)
  · exact isClosed_iInter fun v => isClosed_iInter fun a =>
      localOne (v,i) (fun s => a ∈ s.out → rev a ∉ s.inc)
  · exact isClosed_iInter fun v => isClosed_iInter fun a =>
      localTwo (v,i) (v * edge a,i) (fun s => a ∈ s.1.out ↔ a ∈ s.2.inc)
  · exact isClosed_iInter fun v => isClosed_iInter fun a =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
      localTwo (v,i) (v * FreeGroup.mk a.1,a.2) (fun s =>
        s.1.inc.Nonempty → s.2 = r.witness (FreeGroup.mk a.1,a.2))

theorem isClosed_agrees (j b : ℕ) (x : Raw) : IsClosed {y : Raw | Agrees j b y x} := by
  unfold Agrees
  simp only [ofPred_forall]
  exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply (FreeGroup.mk w,i)) continuous_const

theorem isClosed_limit (n : ℕ) (p : Plan) : IsClosed (Limit n p) := by
  simp only [Limit,ofPred_forall]
  exact isClosed_iInter fun j => isClosed_legal _ _ _

def boxes (p : Plan) := {z : Raw | ∀ a, fits (p a.2) (z a)}

theorem compact_boxes (p : Plan) : IsCompact (boxes p) := by
  apply isCompact_pi_infinite (s := fun a : Γ × ℕ => {s | fits (p a.2) s})
  intro a
  let F := (p a.2).slots.powerset
  have fin : {s | fits (p a.2) s}.Finite := by
    let f := fun t : Finset Slot × Finset Slot × Bool => Star.mk t.1 t.2.1 t.2.2
    apply (((F.finite_toSet).prod (F.finite_toSet.prod (finite_univ (α := Bool)))).image f).subset
    intro s h
    exact ⟨(s.out,s.inc,s.bit),⟨Finset.mem_powerset.mpr h.1,
      Finset.mem_powerset.mpr h.2,mem_univ _⟩,rfl⟩
  exact fin.isCompact

instance : CompactSpace (Space n p) := isCompact_iff_compactSpace.mp
  ((compact_boxes p).of_isClosed_subset (isClosed_limit n p) (fun _ h a => (h a.2).valid a.1))

instance : ZeroDimensionalSpace (Space n p) :=
  inferInstanceAs (ZeroDimensionalSpace {x : Raw // x ∈ Limit n p})
instance : MetrizableSpace (Space n p) := MetrizableSpace.subtype _

theorem truncate {x : Raw} (h : Through n (plan n) j x) :
    ∃ y ∈ boxes (plan n), Through n (plan n) j y ∧
      ∀ a : Γ × ℕ, a.2 < j → y a = x a := by
  let y : Raw := fun a => if a.2 < j then x a else blank
  have same (v : Γ) (i) (hi : i < j) : y (v,i) = x (v,i) := ite_eq_left hi
  refine ⟨y,?_,?_,fun _ h => ite_eq_left h⟩
  · intro a
    by_cases lt : a.2 < j
    · rw [show y a = x a from ite_eq_left lt]
      exact (h _ lt).valid _
    · simp [y,lt,fits,blank]
  · intro i hi
    refine ⟨fun v => by rw [same _ i hi]; exact (h i hi).sizes v,
      fun v => by rw [same _ i hi]; exact (h i hi).valid v,?_,?_,?_⟩
    · intro v a
      rw [same _ i hi]
      exact (h i hi).sep v a
    · intro v a
      rw [same _ i hi,same _ i hi]
      exact (h i hi).linked v a
    · intro v pos inc a ha
      rw [same _ i hi] at inc
      rw [same _ _ ((older n i a ha).1.trans hi)]
      exact (h i hi).landing v pos inc a ha

theorem extend_all (hn : 2 ≤ n) {x : Raw} (h : Through n (plan n) j x) :
    ∃ y : Space n (plan n), Agrees j (plan n j).start y.val x := by
  let s := (boxes (plan n)) ∩ {y : Raw | Agrees j (plan n j).start y x}
  have compact : IsCompact s :=
    (compact_boxes _).inter_right (isClosed_agrees _ _ _)
  have nonempty : (s ∩ ⋂ i, {y : Raw | Legal n i (plan n i) y}).Nonempty := by
    apply compact.inter_iInter_nonempty _ (fun i => isClosed_legal _ _ _)
    intro u
    let k := j + u.sup id + 1
    obtain ⟨y,agree,hy⟩ := extend_many hn h (show j ≤ k by unfold k; omega)
    obtain ⟨z,bz,hz,seen⟩ := truncate hy
    refine ⟨z,⟨bz,?_⟩,?_⟩
    · intro w hw i hi
      exact (seen (FreeGroup.mk w,i) (by change i < k; unfold k; omega)).trans (agree w hw i hi)
    · exact mem_iInter₂.mpr fun i hi => hz i (by
        have : i ≤ u.sup id := Finset.le_sup (f := id) hi
        unfold k
        omega)
  obtain ⟨y,⟨_,a⟩,b⟩ := nonempty
  exact ⟨⟨y,fun i => mem_iInter.mp b i⟩,a⟩

theorem nonempty (hn : 2 ≤ n) : Nonempty (Space n (plan n)) := by
  obtain ⟨y,_⟩ := extend_all hn (x := fun _ => blank) (j := 0)
    (fun _ h => (Nat.not_lt_zero _ h).elim)
  exact ⟨y⟩

end Paper7.Recurrent
