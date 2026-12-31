import FiniteSeries.Examples

/-! # §6.1. Identifying the generated group with the printed semidirect product -/

noncomputable section
namespace FiniteSeries.Model
open Set DihedralGroup Lamps
open scoped Classical Pointwise commutatorElement
open SemidirectProduct
variable {Q : Type} [Group Q] (χ : Q →* Multiplicative ℤ)


abbrev RowsOnly := ∀ d : ℕ, ℤ → Row d
def layer : Subgroup RowsOnly :=
  Subgroup.closure (Set.range (fun i => (A i).1) ∪ Set.range (fun i => (B i).1))

theorem first_mem {n : ℕ} {x : Base} (h : x ∈ window n) : x.1 ∈ layer := by
  induction h using Subgroup.closure_induction with
  | mem x e =>
    rw [gen_mem] at e
    rcases e with ⟨i,_,rfl⟩|⟨i,_,rfl⟩|⟨_,_,_,rfl⟩
    · exact Subgroup.subset_closure (.inl ⟨i,rfl⟩)
    · exact Subgroup.subset_closure (.inr ⟨i,rfl⟩)
    exact layer.one_mem
  | one => exact layer.one_mem
  | mul _ _ _ _ a b => exact layer.mul_mem a b
  | inv _ _ a => exact layer.inv_mem a

theorem full_layer (q : Q) (u : (χ q).toAdd = 1)
    {x : RowsOnly} (h : x ∈ layer) : inl (x,1) ∈ group χ := by
  have r (v : Base) (e : (inl v : World χ) ∈ group χ) (i : ℤ) :
      inl (shift i v) ∈ group χ := by
    rw [← run χ q u]
    have m := (group χ).zpow_mem (up χ q).property i
    exact (group χ).mul_mem ((group χ).mul_mem m e) ((group χ).inv_mem m)
  let f : RowsOnly →* World χ := inl.comp (MonoidHom.inl _ _)
  suffices layer ≤ (group χ).comap f from this h
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · have p := r (A 0) (a χ).val.property i
    rw [shift_A,zero_add] at p
    exact p
  have p := r (B 0) (b χ).val.property i
  rw [shift_B,zero_add] at p
  exact p

theorem collect_lights {D : Subgroup (World χ)} (l : ∀ i g, inl (light i g) ∈ D)
    {x : ℤ → Lamp} {I : Finset ℤ} (h : x ∈ box I) : inl (1,x) ∈ D := by
  induction I using Finset.induction_on generalizing x with
  | empty =>
    have e : x = 1 := funext (fun j => h j (by simp))
    rw [e]
    exact D.one_mem
  | @insert i I _ ih =>
    let y (j : ℤ) := if j = i then (1:Lamp) else x j
    have e : y ∈ box I := by
      intro j hj
      by_cases b : j = i
      · simp [y,b]
      simpa [y,b] using h j (by simp [b,hj])
    have t := D.mul_mem (l i (x i)) (ih e)
    rw [← map_mul] at t
    have w : light i (x i) * (1,y) = (1,x) := by
      apply Prod.ext
      · exact one_mul _
      funext j
      by_cases b : j = i <;> simp [light,y,b]
    rw [w] at t
    exact t

theorem full_lamps (q : Q) (u : (χ q).toAdd = 1)
    {x : ℤ → Lamp} {I : Finset ℤ} (h : x ∈ box I) : inl (1,x) ∈ group χ := by
  apply collect_lights χ _ h
  intro i g
  have p := run χ q u i (light 0 g)
  rw [shift_light,zero_add] at p
  rw [← p]
  have m := (group χ).zpow_mem (up χ q).property i
  exact (group χ).mul_mem ((group χ).mul_mem m (lamp χ g).property)
    ((group χ).inv_mem m)

/-- Precisely the reflection subgroup times the restricted lamp sum over Q. -/
theorem membership (q : Q) (u : (χ q).toAdd = 1) (g : World χ) :
    g ∈ group χ ↔ g.left.1 ∈ layer ∧ ∃ I : Finset ℤ, g.left.2 ∈ box I := by
  constructor
  · intro h
    obtain ⟨n,p⟩ := bounded χ ⟨g,h⟩
    exact ⟨first_mem p,rangeI n,lamp_support p⟩
  rintro ⟨l,I,b⟩
  have z := (group χ).mul_mem (full_layer χ q u l) (full_lamps χ q u b)
  have e : ((g.left.1,1) : Base)*(1,g.left.2) = g.left := Prod.ext (mul_one _) (one_mul _)
  rw [← map_mul,e] at z
  rw [← inl_left_mul_inr_right g]
  exact (group χ).mul_mem z (up χ _).property

/-- Every row lies in the restricted direct sum even though the ambient
translation action is on the unrestricted product. -/
theorem rows_supported (g : group χ) (d : ℕ) :
    ∃ I : Finset ℤ, ∀ j ∉ I, g.val.left.1 d j = 1 := by
  obtain ⟨n,p⟩ := bounded χ g
  have e := window_mono (Nat.le_add_right n d) p
  exact ⟨_,head_support e d (by omega)⟩

#print axioms membership
#print axioms rows_supported

end FiniteSeries.Model
