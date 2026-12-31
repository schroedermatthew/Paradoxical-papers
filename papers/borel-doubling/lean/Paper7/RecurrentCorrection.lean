import Paper7.RecurrentGameBase

/-! # Paper 7, §6.5. The antisymmetric blank correction

A test directed out from a vertex has the bound β for an arrow,
−β for an incoming arrow, and the majorant u for a blank. Subtracting
this bound from u leaves exactly the adjusted incoming and outgoing
terms. The sum of u over a complete level vanishes.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Recurrent.Game.Values
variable {n k : ℕ} {P : FreeScores n k} (G : Values P)

def u (a : Slot) (t : ℤ) :=
  if a.2 then G.blank (a.1,true) t else -G.blank (a.1,true) t

@[simp] theorem u_rev (a : Slot) (t : ℤ) : G.u (rev a) t = -G.u a t := by
  rcases a with ⟨i,_|_⟩ <;> simp [u,rev]

theorem major (a : Slot) (t : ℤ) : G.blank a t ≤ G.u a t := by
  have h := G.anti a t
  rcases a with ⟨i,_|_⟩ <;> simp [rev,u] at *
  omega

def A (a : Slot) (t : ℤ) := G.β a t - G.u a t
def B (i : ℕ) (a : Slot) (t : ℤ) := G.β a t - G.u a (t + (plan n i).height)

def cost (i : ℕ) (s : Star) (t : ℤ) :=
  (∑ a ∈ s.inc, G.A a t) - ∑ a ∈ s.out, G.B i a (t - (plan n i).height)

def test (i : ℕ) (s : Star) (t : ℤ) (a : Slot) :=
  if a ∈ s.out then G.β a (t - (plan n i).height)
  else if rev a ∈ s.inc then -G.β (rev a) t else G.u a t

theorem sum_rev (i : ℕ) (f : Slot → ℤ) :
    (∑ a ∈ (plan n i).slots, f (rev a)) = ∑ a ∈ (plan n i).slots, f a := by
  apply Finset.sum_bij (fun a _ => rev a) (fun _ ha => rev_mem.mpr ha)
    (fun _ _ _ _ h => rev_invol.injective h) _ (fun _ _ => rfl)
  exact fun a ha => ⟨rev a,rev_mem.mpr ha,rev_rev a⟩

theorem cancel (i : ℕ) (s : Star) (hs : fits (plan n i) s)
    (sep : ∀ a ∈ s.out, rev a ∉ s.inc) (t : ℤ) :
    (∑ a ∈ (plan n i).slots, G.test i s t a) = -G.cost i s t := by
  have h := sum_rev (n := n) i (fun a => G.u a t)
  simp only [u_rev,Finset.sum_neg_distrib] at h
  have split (a) : G.test i s t a = G.u a t +
      (if a ∈ s.out then G.B i a (t - (plan n i).height) else 0) -
      (if rev a ∈ s.inc then G.A (rev a) t else 0) := by
    by_cases ha : a ∈ s.out
    · simp only [test,ha,sep a ha,ite_false,ite_true,B,sub_add_cancel]
      omega
    · simp only [test,ha,ite_false,A,u_rev]
      split <;> omega
  simp only [split,Finset.sum_sub_distrib,Finset.sum_add_distrib,cost]
  rw [sum_rev i (fun a => if a ∈ s.inc then G.A a t else 0),
    ← Finset.sum_filter,← Finset.sum_filter]
  have eq (U : Finset Slot) (hu : U ⊆ (plan n i).slots) :
      ((plan n i).slots.filter (fun a => a ∈ U)) = U := by
    ext a
    exact Finset.mem_filter.trans ⟨And.right,fun m => ⟨hu m,m⟩⟩
  rw [eq _ hs.1,eq _ hs.2]
  omega

theorem flip_test (x : Z n) (v : Γ) (a : Slot) (t : ℤ) :
    let i := level n a
    G.test i (x.val (v * edge a,i)) (t - delta x v a) (rev a) =
      - G.test i (x.val (v,i)) t a := by
  dsimp only
  let i := level n a
  have p := (x.property i).linked v a
  have q := (x.property i).linked (v * edge a) (rev a)
  rw [edge_rev,mul_inv_cancel_right] at q
  have sep := (x.property i).sep v a
  unfold i at p q sep
  simp only [test,delta,rev_rev,← p,q,u_rev]
  by_cases ho : a ∈ (x.val (v,level n a)).out
  · simp only [ho,sep ho,ite_true,ite_false]
  · simp only [ho,ite_false]
    split <;> simp

end Paper7.Recurrent.Game.Values
