import FiniteSeries.Rows
import FiniteSeries.Lamps
import FiniteSeries.Heisenberg

/-! # §§6.1–6.4. Consequences of the mixed example's group data -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

open Paint
namespace Mixed

variable {Q : Type} [Group Q] {π : G →* Q} {L : Subgroup G} [L.Normal]

/-- For the printed series the first two factors are abelian. -/
theorem color [StandardBorelSpace X] [MeasurableConstSMul G X]
    (loc : LocallyFinite π) (sub : L ≤ π.ker)
    (met : ⁅⁅L,L⁆,⁅L,L⁆⁆ ≤ ⊥) (fc : FC L π.ker) (D : Balls G) : D.Uniform π X := by
  obtain ⟨R,r⟩ := interior D
  intro k
  let T := D.B k
  have reg : Preserved G (fun _ : X → ℕ => True) := fun _ _ _ _ _ => trivial
  have b : AtTerm π R ⊥ T X (fun _ => True) := start (fun _ m => D.inv m)
  have low : ⁅L,L⁆ ≤ π.ker := (Subgroup.commutator_le_left L L).trans sub
  have q := successor reg loc low (fc_slow loc low (abelian_fc _ _ met)) b
  have p := successor reg loc sub (fc_slow loc sub (abelian_fc _ _ le_rfl)) q
  have a := successor reg loc le_rfl (fc_slow loc le_rfl fc) p
  refine ⟨F (T.card+1),?_⟩
  intro K f i h
  have w : Width K π.ker T T := by
    refine ⟨Finset.Subset.refl _,fun t ht x hx => ⟨_,ht,1,K.one_mem,?_⟩⟩
    simpa only [inv_one,mul_one] using Subgroup.Normal.conj_mem _ (h hx) t
  obtain ⟨c,H,d,v,hf,hr,hh⟩ := a K f (fun g hg => (r g).mpr (i g hg)) h _
    (fun g hg => (r g).mpr ⟨k,hg⟩) w
  exact ⟨c,H,fun _ => d.1.eq measurable_const,v,d.2.1,hf,fun g hg => (r g).mp (hr hg),
    hh,d.2.2.1⟩

theorem finite_image {P : Type} [Group P] (ρ : G →* P) (L : Subgroup G)
    (lf : ∀ S : Set G, S.Finite → S ⊆ L → (↑(Subgroup.closure S) : Set G).Finite)
    (fg : Group.FG (L.map ρ)) : (ρ '' (↑L : Set G)).Finite := by
  obtain ⟨V,e⟩ := Subgroup.isMulFG_iff.mp fg
  have s : (↑V : Set P) ⊆ ρ '' (↑L : Set G) := by
    rw [← Subgroup.coe_map,← e]
    exact Subgroup.subset_closure
  obtain ⟨S,h,f,r⟩ := V.finite_toSet.exists_subset_finite_image_eq s
  have z := (lf S f h).image ρ
  rw [← Subgroup.coe_map,MonoidHom.map_closure,r,e,Subgroup.coe_map] at z
  exact z

/-- Proposition 5 after supplying the two lamp systems. The finite-image
premise for alternative projections is stated via finite generation. -/
theorem proposition5_of_layers [Countable G] [StandardBorelSpace X]
    [MeasurableConstSMul G X] [Group.IsNilpotent Q]
    (loc : LocallyFinite π) (sub : L ≤ π.ker)
    (met : ⁅⁅L,L⁆,⁅L,L⁆⁆ ≤ ⊥) (fc : FC L π.ker)
    (t : G) (a b : L) (s : Rows.Sites t a b)
    (f : Lamps.Lamp →* G) (inj : Function.Injective f)
    (dis : ∀ n : ℕ, 0 < n → ∀ u v : Lamps.Lamp, f u * Forward t (f v) n =
      Forward t (f v) n * f u) :
    Hyperfinite G X ∧ (∀ H : Subgroup G, H.FiniteIndex → ¬ Group.IsSolvable H) ∧
      (¬ Slow ⊥ π.ker) := by
  have vn : LocalVN Q := fun _ => Group.IsNilpotent.isVirtuallyNilpotent inferInstance
  refine ⟨(theorem2_of_uniform π loc (fun _ => color loc sub met fc _)
    (polynomial π vn)).1,fun H _ => Lamps.not_virtual t f inj dis H,?_⟩
  exact fast_slow loc (sub a.property) (sub b.property) (Rows.direct s)

/-- For every alphabet generating G, both tests fail for each kernel
with finitely generated image of the reflection subgroup. -/
theorem alternative {t : G} {a b : L} (s : Rows.Sites t a b)
    (lf : ∀ S : Set G, S.Finite → S ⊆ L → (↑(Subgroup.closure S) : Set G).Finite)
    (loc : LocallyFinite π) (fg : Group.FG (L.map π))
    {A : Alphabet G} (h : Generates A) :
    (¬ Ratio (fun n => (↑(short A π.ker n) : Set G).ncard)) ∧
    ∀ H : ℕ → Subgroup G, (∀ i, (↑(H i) : Set G).Finite) → Monotone H →
      (∀ g ∈ π.ker, ∃ a, g ∈ H a) → Stepwise A H →
      ¬ Ratio (fun n => (↑(H n) : Set G).ncard) := by
  have l := Rows.obstruction s loc (finite_image π L lf fg)
  exact ⟨fun r => l (from_ball loc h r),
    fun H fin m ex step r => l (from_stepwise loc h H fin m ex step r)⟩

#print axioms proposition5_of_layers
#print axioms alternative

end Mixed
end FiniteSeries
