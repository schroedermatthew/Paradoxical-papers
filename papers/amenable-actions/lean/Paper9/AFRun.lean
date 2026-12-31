import Paper9.AFStage

/-! Nested cut sets shrink to q. Their images shrink to the fixed
successor of q. Every point has an eventually constant successor. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.AF

variable {X : Type} [TopologicalSpace X] {R : X → X → Prop} {A B C U : Set X}

variable {b : Base R} {q : X}

structure Run (b : Base R) (q : X) where
  s : ℕ → Stage b q
  step : ∀ n, Step (s n) (s (n+1))
  p : X
  point : ∀ n, (s n).T q = p
  source : ∀ V, IsOpen V → q ∈ V → ∃ n, (s n).free ⊆ V
  target : ∀ V, IsOpen V → p ∈ V → ∃ n, MapsTo (s n).T (s n).free V

theorem run [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X] [PerfectSpace X]
    [FirstCountableTopology X] (b : Base R) (q : X) : Nonempty (Run b q) := by
  obtain ⟨t⟩ := start b q
  let p := t.T q
  let K := {a : Stage b q // a.T q = p}
  obtain ⟨U,hU,bU⟩ := (nhds_basis_opens q).exists_antitone_subbasis
  obtain ⟨V,hV,bV⟩ := (nhds_basis_opens p).exists_antitone_subbasis
  have step (n : ℕ) (a : K) : ∃ c : K, Step a.val c.val ∧
      c.val.free ⊆ U n ∧ MapsTo c.val.T c.val.free (V n) := by
    obtain ⟨c,h,k,g⟩ := next a.val (hU n).2 (hU n).1 (hV n).2
      (show a.val.T q ∈ V n from a.property.symm ▸ (hV n).1)
    exact ⟨⟨c,(h.fix _ c.point).trans a.property⟩,h,k,g⟩
  choose f hf using step
  let s : ℕ → K := Nat.rec (motive := fun _ => K) ⟨t,rfl⟩ f
  refine ⟨⟨fun n => (s n).val,fun n => (hf n (s n)).1,p,fun n => (s n).property,?_,?_⟩⟩
  · intro W o hw
    obtain ⟨n,h⟩ := bU.mem_iff.mp (o.mem_nhds hw)
    exact ⟨n+1,((hf n (s n)).2.1).trans h⟩
  · intro W o hw
    obtain ⟨n,h⟩ := bV.mem_iff.mp (o.mem_nhds hw)
    exact ⟨n+1,fun _ a => h ((hf n (s n)).2.2 a)⟩

namespace Run
variable (r : Run b q)

theorem stable {i j : ℕ} (le : i ≤ j) (x) (h : x ∉ (r.s i).free) :
    (r.s j).T x = (r.s i).T x ∧ x ∉ (r.s j).free := by
  induction le with
  | refl => exact ⟨rfl,h⟩
  | step _ ih =>
    obtain ⟨e,k⟩ := (r.step _).keep x ih.2
    exact ⟨e.trans ih.1,k⟩

theorem high (n) : n ≤ (r.s n).k := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (r.step n).lt)

theorem kmono : Monotone (fun n => (r.s n).k) :=
  monotone_nat_of_le_succ fun n => (r.step n).lt.le

variable [T2Space X]

theorem expires (x : X) (h : x ≠ q) : ∃ n, x ∉ (r.s n).free := by
  obtain ⟨n,s⟩ := r.source {x}ᶜ isClosed_singleton.isOpen_compl (Ne.symm h)
  exact ⟨n,fun k => s k rfl⟩

theorem limit (r : Run b q) : ∃ f : X → X,
    ∀ x, ∃ n, ∀ m ≥ n, (r.s m).T x = f x := by
  have pt (x : X) : ∃ y, ∃ n, ∀ m ≥ n, (r.s m).T x = y := by
    by_cases h : x = q
    · subst x
      exact ⟨r.p,0,fun m _ => r.point m⟩
    obtain ⟨n,hn⟩ := r.expires _ h
    exact ⟨_,n,fun _ le => (r.stable le _ hn).1⟩
  choose f hf using pt
  exact ⟨f,hf⟩

end Run
end Paper9.AF
