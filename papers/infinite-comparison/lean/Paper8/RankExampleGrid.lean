import Paper8.RankExampleBasis
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! §7.4. Boxes in the integer lattice force polynomial growth of
degree at least the nilpotency class. The generators in the lattice
have bounded length depending only on the chosen summand. -/

open SemidirectProduct Finset
open scoped Classical
noncomputable section
namespace Paper8.Jordan
variable {c : ℕ} {G : Type} [Group G]

def tr (x : A c) : Target c := inl (Multiplicative.ofAdd x)

theorem tr_inj : Function.Injective (tr (c := c)) :=
  inl_injective.comp Multiplicative.ofAdd.injective

theorem tr_add (x y : A c) : tr (x+y) = tr x * tr y := map_mul _ _ _

theorem synthesis (hc : 0 < c) (a : A c) (m : ℕ) (U : ℕ → Factor c → Prop)
    (base : U 0 1) (add : ∀ n k x y, U n x → U k y → U (n+k) (x*y))
    (keys : ∀ i : Fin c, U m ((basis c i.val)^(a i))) :
    ∃ b, U (c*m) b ∧ onto hc b = tr a := by
  let e (i : Fin c) := a i • (unitVec c i.val).toAdd
  have aux (s : Finset (Fin c)) :
      ∃ b, U (s.card*m) b ∧ onto hc b = tr (∑ i ∈ s, e i) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1,by simpa using base,?_⟩
      rw [map_one,sum_empty]
      exact (map_one inl).symm
    | @insert i s hi ih =>
      obtain ⟨b,hb,he⟩ := ih
      rw [card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm,sum_insert hi,tr_add]
      refine ⟨_,add _ _ _ _ (keys i) hb,?_⟩
      rw [map_mul,he,map_zpow,basis_image,← map_zpow]
      rfl
  have eq : (∑ i : Fin c, e i) = a := by
    funext j
    change Pi.evalAddMonoidHom (fun _ : Fin c => ℤ) j (∑ i : Fin c, e i) = _
    rw [map_sum,sum_eq_single j]
    · change a j • (if j.val = j.val then (1:ℤ) else 0) = a j
      simp
    · intro i _ hn
      change a i • (if j.val = i.val then (1:ℤ) else 0) = 0
      simp [show j.val ≠ i.val from fun h => hn (Fin.ext h.symm)]
    · simp
  simpa only [card_univ,Fintype.card_fin,eq] using aux univ

theorem onto_surjective (hc : 0 < c) : Function.Surjective (onto hc) := by
  intro g
  obtain ⟨b,_,hb⟩ := synthesis hc g.left.toAdd 0 (fun _ _ => True) trivial
    (fun _ _ _ _ _ _ => trivial) (fun _ => trivial)
  have eq : z^g.right.toAdd = g.right := by
    apply Multiplicative.toAdd.injective
    change g.right.toAdd • (1:ℤ) = _
    simp
  refine ⟨b * (gen c 0)^g.right.toAdd,?_⟩
  rw [map_mul,hb,map_zpow,gen_zero,← map_zpow,eq]
  exact inl_left_mul_inr_right _

theorem grid (hc : 0 < c) (ι : Factor c →* G) (hinj : Function.Injective ι) (n : ℕ) :
    n ^ c ≤ (wordBall (pair ι) (c*(n*lengthBound c))).card := by
  let a (u : Fin c → Fin n) : A c := fun i => (u i).val
  choose b hb he using fun u : Fin c → Fin n =>
    synthesis hc (a u) (n * lengthBound c) (fun k x => ι x ∈ wordBall (pair ι) k)
      (by rw [map_one]; exact wordBall.one _ _)
      (fun _ _ _ _ hx hy => by rw [map_mul]; exact wordBall.mul hx hy)
      (fun i => by simp only [a,zpow_natCast]; exact multiples ι n (u i) i)
  have inj : Function.Injective (fun u => ι (b u)) := by
    intro u v h
    have eq := congrArg (onto hc) (hinj h)
    rw [he,he] at eq
    funext i
    apply Fin.ext
    exact Int.ofNat_injective (congrFun (tr_inj eq) i)
  have sub : univ.image (fun u => ι (b u)) ⊆ wordBall (pair ι) (c*(n*lengthBound c)) := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact hb u
  simpa [card_image_of_injective _ inj,Fintype.card_fun] using card_le_card sub

end Paper8.Jordan
