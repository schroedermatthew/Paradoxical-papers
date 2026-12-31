import FiniteDeadlines.Coarsen

/-! §3.1. Finite witnesses and the limiting partition in Lemma 3. -/
noncomputable section
open Set Filter Topology MulAction
open scoped Classical
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X]

namespace Balls
variable {B : Balls G} {m n : ℕ} {x y z : X}

theorem stay (B : Balls G) (n : ℕ) (x : X) : B.close n x x :=
  ⟨1,B.one _,one_smul _ _⟩

theorem rev (h : B.close n x y) : B.close n y x := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨g⁻¹,B.inv hg,inv_smul_smul _ _⟩

theorem tri (h : B.close m x y) (k : B.close n y z) : B.close (m+n) x z := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨a,ha,rfl⟩ := k
  rw [Nat.add_comm]
  exact ⟨a*g,B.mul ha hg,mul_smul _ _ _⟩

theorem widen (le : m ≤ n) (h : B.close m x y) : B.close n x y := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨g,B.mono le hg,rfl⟩

def around (B : Balls G) (n : ℕ) (x : X) := {y | B.close n x y}

theorem finite (B : Balls G) (n : ℕ) (x : X) : (B.around n x).Finite :=
  ((B.K n).finite_toSet.image (fun g => g • x)).subset fun _ h => h

end Balls

def AsdimGroup (B : Balls G) (d : ℕ) := ∀ r : ℕ, 0 < r →
  ∃ (R : Setoid G) (m : ℕ), (∀ ⦃x y : G⦄, R x y → B.close m x y) ∧
    ∀ x, (cell R '' B.around r x).encard ≤ ↑(d+1)

theorem limit_partition {B : Balls G} [Countable G] {d m r : ℕ}
    (P : ℕ → Setoid G)
    (diam : ∀ n, ∀ x ∈ B.K n, ∀ y ∈ B.K n, P n x y → B.close m x y)
    (over : ∀ n, ∀ x ∈ B.K n,
      (cell (P n) '' (B.around r x ∩ (B.K n : Set G))).encard ≤ ↑(d+1)) :
    ∃ R : Setoid G, (∀ ⦃x y : G⦄, R x y → B.close m x y) ∧
      ∀ x, (cell R '' B.around r x).encard ≤ ↑(d+1) := by
  let u (n : ℕ) (p : G × G) : Bool := decide (P n p.1 p.2)
  obtain ⟨f,φ,mono,lim⟩ := CompactSpace.tendsto_subseq u
  have stab (x y : G) : ∀ᶠ n in atTop, (P (φ n) x y ↔ f (x,y) = true) := by
    have eq : ∀ᶠ n in atTop, u (φ n) (x,y) = f (x,y) :=
      (tendsto_pi_nhds.mp lim (x,y)) ((isOpen_discrete _).mem_nhds (mem_singleton _))
    filter_upwards [eq] with n h
    rw [← h]
    simp [u]
  have large (x : G) : ∀ᶠ n in atTop, x ∈ B.K (φ n) := by
    obtain ⟨k,hk⟩ := B.full x
    exact (eventually_ge_atTop k).mono fun n hn => B.mono (hn.trans (mono.id_le n)) hk
  have he : Equivalence (fun x y => f (x,y) = true) := by
    refine ⟨fun x => ?_,fun {x y} h => ?_,fun {x y z} hx hy => ?_⟩
    · obtain ⟨n,h⟩ := (stab x x).exists
      exact h.mp ((P _).refl x)
    · obtain ⟨n,k,l⟩ := ((stab x y).and (stab y x)).exists
      exact l.mp ((P _).symm (k.mpr h))
    obtain ⟨n,k,l,q⟩ := ((stab x z).and ((stab x y).and (stab y z))).exists
    exact k.mp ((P _).trans (l.mpr hx) (q.mpr hy))
  let R : Setoid G := ⟨_,he⟩
  refine ⟨R,fun {x y} h => ?_,fun x => ?_⟩
  · obtain ⟨n,hx,hy,k⟩ := ((large x).and ((large y).and (stab x y))).exists
    exact diam _ _ hx _ hy (k.mpr h)
  have b := B.finite r x
  have ev : ∀ᶠ n in atTop, ∀ y ∈ B.around r x, y ∈ B.K (φ n) ∧
      ∀ z ∈ B.around r x, (P (φ n) y z ↔ R y z) :=
    (eventually_all_finite b).mpr fun y _ => (large y).and
      ((eventually_all_finite b).mpr fun z _ => stab y z)
  obtain ⟨n,hx,H⟩ := ((large x).and ev).exists
  refine le_trans (overlap_of_labels R _ (cell (P (φ n))) _ ?_ ?_) (over _ x hx)
  · exact fun y hy => ⟨y,⟨hy,(H y hy).1⟩,rfl⟩
  exact fun y hy z hz eq => ((H y hy).2 z hz).mp (eq.symm.subset ((P (φ n)).refl z))

end FiniteDeadlines
