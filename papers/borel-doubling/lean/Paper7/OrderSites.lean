import Paper7.OrderActions

/-! # Paper 7, §10.1. Infinite branches of the attached trees

At each vertex with arbitrarily deep outside descendants choose one such
child. The enlarged family of sites then has finite attached trees.
-/

noncomputable section
open Classical Function Set
namespace Paper7.Ordering
open Pairing

variable {X I : Type} [MeasurableSpace X]

/-- Choose an available label by its first index. -/
theorem finite_choice [Fintype I] [Nonempty I] (P : X → I → Prop)
    (hm : ∀ i, MeasurableSet {x | P x i}) (hp : ∀ x, ∃ i, P x i) :
    ∃ a : X → I, BorelChoice a ∧ ∀ x, P x (a x) := by
  let e := Fintype.equivFin I
  let u := fun n : ℕ => if h : n < Fintype.card I then e.symm ⟨n,h⟩ else Classical.arbitrary I
  have hit (x) : ∃ n, P x (u n) := by
    obtain ⟨i,hi⟩ := hp x
    exact ⟨(e i).val,by simpa [u,(e i).isLt] using hi⟩
  have h : BorelChoice (fun x => Nat.find (hit x)) :=
    fun n => (measurable_find hit (fun _ => hm _)) (measurableSet_singleton n)
  exact ⟨_,h.comp u,fun x => Nat.find_spec (hit x)⟩

structure Sites (I X : Type) [MeasurableSpace X] (R : X → X → Prop) (r : ℕ) where
  g : I → X ≃ X
  forward : ∀ i, Measurable (g i)
  inverse : ∀ i, Measurable (g i).symm
  short : ∀ i x, Steps R 1 x (g i x)
  a : X → I
  label : BorelChoice a
  root : Set X
  roots : MeasurableSet root
  distance : X → ℕ
  down : ∀ x, x ∉ root → distance (parent g a x) < distance x
  next : X → X
  regular : Measurable next
  maps : MapsTo next root root
  inj : InjOn next root
  bound : ∀ x ∈ root, Steps R r x (next x)
  height : X → ℕ
  rise : ∀ x ∈ root, height x < height (next x)

namespace Sites

variable {R : X → X → Prop} {r : ℕ} (A : Sites I X R r)

abbrev up := parent A.g A.a
def child (x : X) (i : I) := (A.g i).symm x

theorem parent_child {x i} (h : A.a (A.child x i) = i) : A.up (A.child x i) = x := by
  unfold up parent
  rw [h]
  exact Equiv.apply_symm_apply _ _

def alive : ℕ → X → Prop
  | 0, x => x ∉ A.root
  | n+1, x => x ∉ A.root ∧ ∃ i, A.a (A.child x i) = i ∧ alive n (A.child x i)

def tall (x : X) := ∀ n, A.alive n x

theorem earlier (n : ℕ) (x) (h : A.alive (n+1) x) : A.alive n x := by
  induction n generalizing x with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨hx,i,hi,hh⟩ := h
    exact ⟨hx,i,hi,ih _ hh⟩

theorem outside {n x} (h : A.alive n x) : x ∉ A.root := by
  cases n with
  | zero => exact h
  | succ => exact h.1

variable [Fintype I]

theorem up_borel : Measurable A.up := measurable_switch A.label (fun i => A.g i) A.forward

theorem alive_measurable (n : ℕ) : MeasurableSet {x | A.alive n x} := by
  induction n with
  | zero => exact A.roots.compl
  | succ n ih =>
    have eq : {x | A.alive (n+1) x} = A.rootᶜ ∩
        ⋃ i, {x | A.a (A.child x i) = i} ∩ {x | A.alive n (A.child x i)} := by
      ext; simp [alive]
    rw [eq]
    exact A.roots.compl.inter (MeasurableSet.iUnion fun i =>
      ((A.label i).preimage (A.inverse i)).inter (ih.preimage (A.inverse i)))

theorem tall_measurable : MeasurableSet {x | A.tall x} := by
  have eq : {x | A.tall x} = ⋂ n, {x | A.alive n x} := by ext; simp [tall]
  rw [eq]
  exact MeasurableSet.iInter A.alive_measurable

theorem deep_child (x : X) (h : ∀ n, ∃ i, A.a (A.child x i) = i ∧ A.alive n (A.child x i)) :
    ∃ i, A.a (A.child x i) = i ∧ A.tall (A.child x i) := by
  by_contra none
  have fail (i : I) : ∃ n, ¬(A.a (A.child x i) = i ∧ A.alive n (A.child x i)) := by
    by_contra! he
    exact none ⟨i,(he 0).1,fun n => (he n).2⟩
  choose n hn using fail
  let N := Finset.univ.sup n
  obtain ⟨i,hi,hd⟩ := h N
  have hle : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
  have ant : Antitone (fun t => {z | A.alive t z}) :=
    antitone_nat_of_succ_le fun j z => A.earlier j z
  exact hn i ⟨hi,ant hle hd⟩

theorem choice [Nonempty I] :
    ∃ b : X → I, BorelChoice b ∧ ∀ x, A.tall x →
      A.a (A.child x (b x)) = b x ∧ A.tall (A.child x (b x)) := by
  refine finite_choice (fun x i => A.tall x → A.a (A.child x i) = i ∧ A.tall (A.child x i)) ?_ ?_
  · intro i
    simp only [imp_iff_not_or]
    exact A.tall_measurable.compl.union
      (((A.label i).preimage (A.inverse i)).inter (A.tall_measurable.preimage (A.inverse i)))
  · intro x
    by_cases hx : A.tall x
    · obtain ⟨i,hi⟩ := A.deep_child x fun n => (hx (n+1)).2
      exact ⟨i,fun _ => hi⟩
    · exact ⟨A.a x,fun h => (hx h).elim⟩

include A in
theorem enlarge [Nonempty I] (hr : 1 ≤ r) :
    ∃ B : Sites I X R r, ∀ x, ¬ B.tall x := by
  obtain ⟨b,hb,hh⟩ := A.choice
  let c := fun x => A.child x (b x)
  have hc : Measurable c := measurable_switch hb (fun i => (A.g i).symm) A.inverse
  have parent_c (x) (hx : A.tall x) : A.up (c x) = x := A.parent_child (hh x hx).1
  have large (x) (hx : A.tall x) : A.tall (c x) := (hh x hx).2
  let S := A.root ∪ {x | A.tall x}
  let f := fun x => if x ∈ A.root then A.next x else c x
  have stay : MapsTo f S S := by
    intro x hx
    unfold f
    split
    · exact Or.inl (A.maps (by assumption))
    · exact Or.inr (large x (hx.resolve_left (by assumption)))
  have inj : InjOn f S := by
    intro x hx y hy he
    unfold f at he
    split_ifs at he with h₁ h₂ h₂
    · exact A.inj h₁ h₂ he
    · exact ((large y (hy.resolve_left h₂) 0) (he ▸ A.maps h₁)).elim
    · exact ((large x (hx.resolve_left h₁) 0) (he.symm ▸ A.maps h₂)).elim
    · exact (parent_c x (hx.resolve_left h₁)).symm.trans
        ((congrArg A.up he).trans (parent_c y (hy.resolve_left h₂)))
  let rank := fun x => if x ∈ A.root then A.height x else A.distance x
  have hrise (x) (hx : x ∈ S) : rank x < rank (f x) := by
    by_cases h : x ∈ A.root
    · simpa [f,rank,h,A.maps h] using A.rise x h
    · have t := hx.resolve_left h
      have ho : c x ∉ A.root := large x t 0
      have lt := A.down _ ho
      change A.distance (A.up (c x)) < _ at lt
      rw [parent_c x t] at lt
      simpa [f,rank,h,ho] using lt
  have hbound (x) (hx : x ∈ S) : Steps R r x (f x) := by
    unfold f
    split
    · exact A.bound x (by assumption)
    · simpa [c,child] using ((A.short (b x) (c x)).rev.weaken hr)
  let B : Sites I X R r :=
    ⟨A.g,A.forward,A.inverse,A.short,A.a,A.label,S,A.roots.union A.tall_measurable,
      A.distance,fun x hx => A.down x (fun h => hx (Or.inl h)),f,
      Measurable.ite A.roots A.regular hc,stay,inj,hbound,rank,hrise⟩
  have sub (n) (x) (h : B.alive n x) : A.alive n x := by
    induction n generalizing x with
    | zero => exact fun hh => h (Or.inl hh)
    | succ n ih =>
      obtain ⟨hx,i,hi,hd⟩ := h
      exact ⟨fun hh => hx (Or.inl hh),i,hi,ih _ hd⟩
  exact ⟨B,fun x hx => hx 0 (Or.inr (show A.tall x from fun n => sub n x (hx n)))⟩

end Sites
end Paper7.Ordering
