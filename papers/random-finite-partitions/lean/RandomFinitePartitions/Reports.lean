import RandomFinitePartitions.Uniform

/-! # §2.2. Countably many finite rational probability rows

A report records the positive integer multiplicity of each active color.
Upon scaling to a common denominator, the tickets for one color form an
initial interval. Intersections of intervals therefore realize minima.
-/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling

abbrev C := ℕ × ℕ
abbrev Ticket := Σ _ : C, ℕ

structure Report where
  active : Finset C
  count : C → ℕ
  mem : ∀ c, c ∈ active ↔ count c ≠ 0
  nonempty : active.Nonempty

namespace Report

instance : Countable Report := by
  let f (p : Report) := p.active.image fun c => (c,p.count c)
  apply Function.Injective.countable (f := f)
  rintro ⟨s,u,h,e⟩ ⟨t,v,k,m⟩ eq
  change s.image (fun c => (c,u c)) = t.image (fun c => (c,v c)) at eq
  have rel (c : C) (j : ℕ) : (c ∈ s ∧ u c = j) ↔ c ∈ t ∧ v c = j := by
    simpa only [Finset.mem_image,Prod.mk.injEq,and_left_comm,exists_eq_left] using (show (c,j) ∈ s.image (fun c => (c,u c)) ↔
      (c,j) ∈ t.image (fun c => (c,v c)) by rw [eq])
  have st : s = t := by
    ext c
    exact ⟨fun a => ((rel c _).mp ⟨a,rfl⟩).1,fun a => ((rel c _).mpr ⟨a,rfl⟩).1⟩
  subst t
  have uv : u = v := by
    funext c
    by_cases a : c ∈ s
    · exact ((rel c _).mpr ⟨a,rfl⟩).2
    rw [not_iff_not.mpr (h c),not_not] at a
    rw [a]
    by_contra n
    exact (h c).mp ((k c).mpr (Ne.symm n)) a
  subst v
  rfl

instance : MeasurableSpace Report := ⊤
instance : MeasurableSingletonClass Report := ⟨fun _ => trivial⟩

variable (p q : Report)

def den := ∑ c ∈ p.active, p.count c

theorem pos : 0 < p.den := Finset.sum_pos
  (fun c h => Nat.pos_of_ne_zero ((p.mem c).mp h)) p.nonempty

def w (c : C) := (p.count c : ℝ) / p.den

theorem nonneg (c) : 0 ≤ p.w c := by unfold w; positivity

theorem zero {c} (h : c ∉ p.active) : p.count c = 0 := by
  by_contra n
  exact h ((p.mem c).mpr n)

theorem total : HasSum p.w 1 := by
  have eq : ∑ c ∈ p.active, p.w c = 1 := by
    unfold w
    rw [← Finset.sum_div,← Nat.cast_sum]
    exact div_self (by exact_mod_cast p.pos.ne' : (p.den : ℝ) ≠ 0)
  rw [← eq]
  exact hasSum_sum_of_ne_finset_zero fun c h => by simp [w,p.zero h]

def copies (N : ℕ) (c : C) := N / p.den * p.count c
def tickets (N : ℕ) : Finset Ticket := p.active.sigma fun c => Finset.range (p.copies N c)

theorem ticket (N : ℕ) (u : Ticket) : u ∈ p.tickets N ↔ u.2 < p.copies N u.1 := by
  rw [tickets,Finset.mem_sigma,Finset.mem_range]
  exact and_iff_right_of_imp fun h => by
    by_contra n
    simp [copies,p.zero n] at h

theorem copies_eq {N : ℕ} (e : p.den ∣ N) (c : C) : (p.copies N c : ℝ) = N * p.w c := by
  have d : ((N / p.den : ℕ) : ℝ) * p.den = N := by exact_mod_cast Nat.div_mul_cancel e
  have a : (p.den : ℝ) ≠ 0 := by exact_mod_cast p.pos.ne'
  unfold copies w
  rw [Nat.cast_mul,← mul_div_assoc,eq_div_iff a,mul_right_comm,d]

theorem card {N : ℕ} (e : p.den ∣ N) : (p.tickets N).card = N := by
  simp only [tickets,Finset.card_sigma,Finset.card_range,copies,← Finset.mul_sum]
  exact Nat.div_mul_cancel e

theorem common {N : ℕ} (a : p.den ∣ N) (b : q.den ∣ N) :
    ((p.tickets N ∩ q.tickets N).card : ℝ) =
      N * (∑' c, min (p.w c) (q.w c)) := by
  let U := p.active ∪ q.active
  have eq : p.tickets N ∩ q.tickets N =
      U.sigma fun c => Finset.range (min (p.copies N c) (q.copies N c)) := by
    ext u
    rw [Finset.mem_inter,ticket,ticket,Finset.mem_sigma,Finset.mem_range,lt_min_iff]
    exact ⟨fun h => ⟨Finset.mem_union_left _ ((Finset.mem_sigma.mp
      ((p.ticket N u).mpr h.1)).1),h⟩,And.right⟩
  rw [eq,Finset.card_sigma,Nat.cast_sum,tsum_eq_sum (s := U) (fun c h => by
    obtain ⟨l,r⟩ := not_or.mp (mt Finset.mem_union.mpr h)
    simp [w,p.zero l,q.zero r]),Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.card_range,Nat.cast_min,p.copies_eq a,q.copies_eq b,
    mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]

theorem delta {N : ℕ} (a : p.den ∣ N) (b : q.den ∣ N) (hp : 0 < N) :
    (((p.tickets N ∪ q.tickets N) \ (p.tickets N ∩ q.tickets N)).card : ℝ) / N =
      2 * (1 - (∑' c, min (p.w c) (q.w c))) := by
  let U := p.tickets N
  let V := q.tickets N
  have h := Finset.card_union_add_card_inter U V
  have sub : U ∩ V ⊆ U ∪ V := fun i hi => Finset.mem_union_left _ (Finset.mem_inter.mp hi).1
  have k := Finset.card_sdiff_add_card_inter (U ∪ V) (U ∩ V)
  rw [Finset.inter_eq_right.mpr sub] at k
  have d : ((U ∪ V) \ (U ∩ V)).card + 2 * (U ∩ V).card = 2*N := by
    have e : U.card = N := p.card a
    have f : V.card = N := q.card b
    omega
  have eq : (((U ∪ V) \ (U ∩ V)).card : ℝ) + 2 * (U ∩ V).card = 2*(N:ℝ) :=
    by exact_mod_cast d
  rw [div_eq_iff (by exact_mod_cast hp.ne' : (N:ℝ) ≠ 0)]
  unfold U V at eq
  rw [p.common q a b] at eq
  linarith

end Report
end RandomFinitePartitions.Coupling
