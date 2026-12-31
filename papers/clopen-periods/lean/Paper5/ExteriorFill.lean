import Paper5.ExteriorBits

/-! # Filling the exterior of the prescribed holes (§13.3)

The new flow is binary on positive generators and agrees with the
prescribed flow on every edge touching a hole.
-/

noncomputable section
namespace Paper5.Exterior.Family
open Classical Finset Cayley
open scoped Grove

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {k : ℕ} {d : Basis G k} (F : Family d X) (z : F.Omega)

def add (v s : G) := (F.data (F.proj z)).h v s + F.correction z v s

theorem add_skew (v : G) (s) (h : s ∈ d.S) : F.add z (v*s) s⁻¹ = -F.add z v s := by
  rw [add,add,((F.data (F.proj z)).valid _ _ h).2,F.skew]
  ring

theorem exterior {v w : G} (h : F.grove.edge (F.proj z) (site v) (site w)) :
    v ∉ (F.data (F.proj z)).P ∧ w ∉ (F.data (F.proj z)).P :=
  F.hypotheses.ends h

theorem binary_add (v i) : F.add z v (d.pos i) = 0 ∨ F.add z v (d.pos i) = 1 := by
  rw [add,F.corr_pos]
  split
  next h =>
    obtain ⟨a,b⟩ := F.exterior z h.1
    rw [(F.data (F.proj z)).zero _ a (d.pos i) (d.mem (i,true)) b]
    simp
  next => simpa using (F.data (F.proj z)).binary v i

theorem range_add (v s : G) (h : s ∈ d.S) : F.add z v s ∈ Set.Icc (-1) 1 := by
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp h
  cases b
  · have e := F.add_skew z v _ (d.mem (i,false))
    rw [Basis.step_false,inv_inv] at e
    rw [Basis.step_false,Set.mem_Icc]
    have := F.binary_add z (v*(d.pos i)⁻¹) i
    omega
  · rw [Basis.step_true,Set.mem_Icc]
    have := F.binary_add z v i
    omega

theorem keeps (v s : G)
    (h : v ∈ (F.data (F.proj z)).P ∨ v*s ∈ (F.data (F.proj z)).P) :
    F.add z v s = (F.data (F.proj z)).h v s := by
  have no : ¬ F.grove.edge (F.proj z) (site v) (site (v*s)) :=
    fun t => h.elim (F.exterior z t).1 (F.exterior z t).2
  have rev : ¬ F.grove.edge (F.proj z) (site (v*s)) (site v) :=
    fun t => h.elim (F.exterior z t).2 (F.exterior z t).1
  change ¬ F.grove.edge z.val.val.1 _ _ at no rev
  simp [add,correction,F.grove.bit_apply,no,rev]

theorem div (v) : divAt d.S (F.add z) v = (k : ℤ) := by
  have e : divAt d.S (F.add z) v =
      divAt d.S (F.data (F.proj z)).h v + divAt d.S (F.correction z) v :=
    sum_add_distrib
  rw [e,F.divergence,Input.b]
  abel

def complete : FlowSpace d.S (k : ℤ) 1 :=
  ⟨fun v s => ⟨if s ∈ d.S then F.add z v s else 0,by
      split
      · exact F.range_add z _ _ (by assumption)
      · simp⟩,
    fun _ _ hs => ite_eq_right hs,
    fun v s hs => by simp only [ite_eq_left hs,ite_eq_left (d.symm s hs),F.add_skew z v s hs],
    fun v => (sum_congr rfl (fun _ hs => ite_eq_left hs)).trans (F.div z v)⟩

end Paper5.Exterior.Family
