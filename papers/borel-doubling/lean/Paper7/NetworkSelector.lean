import Paper7.NetworkGood

/-! # Paper 7, §14.1. Propagation and Borel choice of an outgoing color -/

noncomputable section
open Paper7.Threshold Paper7.Barrier Classical Set Function
namespace Paper7.TreeGame
variable {n : ℕ}

def Positive (p : EdgeField n) (x : X n) (i : Palette n) :=
  i ∈ (star x).out ∧ 0 < p i (turn i x)

/-- First take a positive arrow. Failing one, use the distance step
when outgoing, and the least outgoing color otherwise. -/
theorem propagatingChoice (p : EdgeField n) (g : X n → Palette n)
    (hp : ∀ c, Measurable (p c)) (hg : ∀ c, MeasurableSet {x | g x = c}) :
    ∃ t : X n → Palette n, (∀ c, MeasurableSet {x | t x = c}) ∧
      (∀ x, t x ∈ (star x).out) ∧
      (∀ x, (∃ i, Positive p x i) → Positive p x (t x)) ∧
      ∀ x, (¬∃ i, Positive p x i) → g x ∈ (star x).out → t x = g x := by
  let P := fun i x => Positive p x i ∨ ((¬∃ j, Positive p x j) ∧
    i ∈ (star x).out ∧ (g x ∉ (star x).out ∨ g x = i))
  have mo (i : Palette n) : MeasurableSet {x : X n | i ∈ (star x).out} :=
    (Set.to_countable {s : Star n | i ∈ s.out}).measurableSet.preimage
      local_star.continuous.measurable
  have mp (i) : MeasurableSet {x | Positive p x i} :=
    (mo i).inter (measurableSet_lt measurable_const ((hp i).comp (continuous_turn i).measurable))
  have mn : MeasurableSet {x | ¬∃ i, Positive p x i} := by
    change MeasurableSet {x | ∃ i, Positive p x i}ᶜ
    rw [Set.ofPred_exists]
    exact (MeasurableSet.iUnion mp).compl
  have mg : MeasurableSet {x | g x ∈ (star x).out} := by
    have eq : {x | g x ∈ (star x).out} = ⋃ i, {x | g x = i} ∩ {x | i ∈ (star x).out} := by
      ext x
      simp
    rw [eq]
    exact MeasurableSet.iUnion fun i => (hg i).inter (mo i)
  have hm (i) : MeasurableSet {x | P i x} :=
    (mp i).union (mn.inter ((mo i).inter (mg.compl.union (hg i))))
  have he (x) : ∃ i, P i x := by
    by_cases h : ∃ i, Positive p x i
    · exact ⟨_,.inl h.choose_spec⟩
    by_cases k : g x ∈ (star x).out
    · exact ⟨g x,.inr ⟨h,k,.inr rfl⟩⟩
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (star x).out.card by rw [Star.sizeOut]; omega)
    exact ⟨i,.inr ⟨h,hi,.inl k⟩⟩
  obtain ⟨t,ht,_,mt⟩ := least_available P hm he
  exact ⟨t,mt,fun x => (ht x).elim And.left (fun h => h.2.1),
    fun x h => (ht x).resolve_right fun k => k.1 h,fun x h k =>
      (((ht x).resolve_left (fun a => h ⟨_,a⟩)).2.2.resolve_left (not_not.mpr k)).symm⟩

/-- In the absence of any positive output, all contributions vanish.
An incoming good arrow of value zero cannot be the decreasing step back. -/
theorem propagate (p : EdgeField n) (g : X n → Palette n) (d : X n → ℕ)
    (nonneg : ∀ x, 0 ≤ div p x) (closer : ∀ x, div p x = 0 → d (turn (g x) x) < d x)
    (valid : ∀ x, g x ∈ (star x).out → d (turn (g x) x) < d x)
    (t : X n → Palette n) (out : ∀ x, t x ∈ (star x).out)
    (pos : ∀ x, (∃ i, Positive p x i) → Positive p x (t x))
    (back : ∀ x, (¬∃ i, Positive p x i) → g x ∈ (star x).out → t x = g x)
    (x : X n) (good : ∀ i ∈ (star x).inc, GoodEdge p g i x) :
    GoodEdge p g (t x) (turn (t x) x) ∧
      ((∃ i ∈ (star x).inc, 0 < p i x) → 0 < p (t x) (turn (t x) x)) := by
  by_cases h : ∃ i, Positive p x i
  · exact ⟨.inl (pos x h).2,fun _ => (pos x h).2⟩
  have left (i) (hi : i ∈ (star x).inc) : 0 ≤ p i x :=
    (good i hi).elim le_of_lt fun a => a.1.ge
  have right (i) (hi : i ∈ (star x).out) : p i (turn i x) ≤ 0 :=
    le_of_not_gt fun e => h ⟨_,hi,e⟩
  have z := nonneg x
  have a := Finset.sum_nonneg left
  have b := Finset.sum_nonpos right
  have zero : div p x = 0 := by unfold div at z ⊢; omega
  unfold div at z
  have li (i) (hi : i ∈ (star x).inc) : p i x = 0 := by
    have := Finset.single_le_sum (f := fun j => p j x) left hi
    have := left i hi
    omega
  have ro (i) (hi : i ∈ (star x).out) : p i (turn i x) = 0 := by
    have := Finset.sum_nonpos (s := (star x).out.erase i) (f := fun j => p j (turn j x))
      (fun j hj => right j (Finset.mem_of_mem_erase hj))
    rw [← Finset.add_sum_erase _ _ hi] at z
    have := right i hi
    omega
  have dec := closer x zero
  have ac : (star x).has (g x) := by
    by_contra bad
    rw [absent bad] at dec
    exact lt_irrefl _ dec
  have e : t x = g x := by
    apply back x h
    apply ac.resolve_left
    intro hi
    have hg := ((good _ hi).resolve_left (by rw [li _ hi]; omega)).2
    have ht := valid (turn (g x) x) (by rw [hg]; exact (linked' _ _).mp hi)
    rw [hg,invol] at ht
    omega
  refine ⟨.inr ⟨ro _ (out x),by rw [invol,e]⟩,?_⟩
  rintro ⟨i,hi,hp⟩
  rw [li i hi] at hp
  omega

end Paper7.TreeGame
