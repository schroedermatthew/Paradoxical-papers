import Paper8.Labels
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Data.Set.Finite.Lattice

/-! §§10–11. Cylinder neighborhoods, a finite list of lamp values and
a spacing of powers separating all corrections on the first factor. -/

open Finset
open scoped Classical
namespace Paper8.Digits

theorem spacing {Q D : Type} [Group Q] [Finite D] (u : Q)
    (hu : Function.Injective fun n : ℕ => u^n)
    (a : D → Q) (ha : Function.Injective a) :
    ∃ k : ℕ, 0 < k ∧ ∀ i j : D, ∀ n m : ℕ, a i * u^(n*k) = a j * u^(m*k) →
      i=j ∧ n=m := by
  let bad := Set.range fun p : D × D => (a p.1)⁻¹ * a p.2
  obtain ⟨l,hl⟩ := ((Set.finite_range fun p : D × D => (a p.1)⁻¹ * a p.2).preimage
    hu.injOn).bddAbove
  let k := l + 1
  have le (i j : D) (n m : ℕ) (h : a i * u^(n*k) = a j * u^(m*k)) : n ≤ m := by
    by_contra! hlt
    have h₁ := Nat.mul_le_mul_right k hlt.le
    have he : u^(n*k-m*k) = (a i)⁻¹ * a j := by
      apply inv_mul_eq_iff_eq_mul.mpr ?_ |>.symm
      apply mul_right_cancel (b := u^(m*k))
      rw [mul_assoc,pow_sub_mul_pow u h₁,h]
    have h₂ : n*k-m*k ≤ l := hl (show u^(n*k-m*k) ∈ bad from ⟨(i,j),he.symm⟩)
    have h₃ := Nat.mul_le_mul_right k hlt
    rw [Nat.succ_mul] at h₃
    unfold k at *
    omega
  refine ⟨k,Nat.succ_pos _,fun i j n m he => ?_⟩
  have hn := le_antisymm (le _ _ _ _ he) (le _ _ _ _ he.symm)
  subst m
  exact ⟨ha (mul_right_cancel he),rfl⟩

variable {X I C : Type} [TopologicalSpace X] [TopologicalSpace C]

theorem cylinder {O : Set (X × (I → C))} (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ (U : Set X) (d : ℕ) (v : Fin d → I) (V : Fin d → Set C),
      IsOpen U ∧ U.Nonempty ∧ Function.Injective v ∧
      (∀ j, IsOpen (V j) ∧ (V j).Nonempty) ∧
      ∀ y : X × (I → C), y.1 ∈ U → (∀ j, y.2 (v j) ∈ V j) → y ∈ O := by
  obtain ⟨⟨x,z⟩,hz⟩ := hn
  obtain ⟨U,W,hu,hw,hx,hwz,sub⟩ := isOpen_prod_iff.mp ho x z hz
  obtain ⟨F,V,hv,sub'⟩ := isOpen_pi_iff.mp hw z hwz
  let e := (Fintype.equivFin F).symm
  let v := fun j => (e j).val
  refine ⟨U,Fintype.card F,v,fun j => V (v j),hu,⟨x,hx⟩,
    Subtype.val_injective.comp e.injective,?_,?_⟩
  · intro j
    obtain ⟨ho',he⟩ := hv _ (e j).property
    exact ⟨ho',_,he⟩
  · rintro ⟨a,f⟩ he h
    refine sub ⟨he,sub' ?_⟩
    intro i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    simpa only [v,hj] using h j

variable [AddCommGroup C] [IsTopologicalAddGroup C] [CompactSpace C]

/-- One entry describes a suitable correction for each possible target
coordinate. Compactness supplies a finite set of entries for all inputs. -/
theorem finite_choices {d : ℕ} {V : Fin d → Set C}
    (hv : ∀ j, IsOpen (V j) ∧ (V j).Nonempty)
    (θ : C) (ht : DenseRange fun n : ℤ => n • θ) :
    ∃ E : Finset (Fin d → ℤ), E.Nonempty ∧
      ∀ x : C, ∃ f ∈ E, ∀ j, x + f j • θ ∈ V j := by
  let U (f : Fin d → ℤ) := ⋂ j, (fun x : C => x + f j • θ) ⁻¹' V j
  have ho (f) : IsOpen (U f) := isOpen_iInter_of_finite fun j =>
    (hv j).1.preimage (continuous_id.add continuous_const)
  have cover : Set.univ ⊆ ⋃ f, U f := by
    intro x _
    have ex (j : Fin d) : ∃ n : ℤ, x + n • θ ∈ V j := by
      obtain ⟨y,hy⟩ := (hv j).2
      exact ht.exists_mem_open ((hv j).1.preimage (continuous_const.add continuous_id :
        Continuous (fun t : C => x + t))) ⟨-x + y,by simpa using hy⟩
    choose f hf using ex
    exact Set.mem_iUnion.mpr ⟨f,Set.mem_iInter.mpr hf⟩
  obtain ⟨E,hE⟩ := isCompact_univ.elim_finite_subcover U ho cover
  have all (x : C) : ∃ f ∈ E, ∀ j, x + f j • θ ∈ V j := by
    obtain ⟨f,hf,he⟩ := Set.mem_iUnion₂.mp (hE (Set.mem_univ x))
    exact ⟨f,hf,Set.mem_iInter.mp he⟩
  obtain ⟨f,hf,_⟩ := all 0
  exact ⟨E,⟨f,hf⟩,all⟩

end Paper8.Digits
