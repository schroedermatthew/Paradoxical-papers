import FiniteSeries.OrbitFinite
import FiniteSeries.Subnormal

/-! # §6.2. The alternative kernel obstruction for all three quotient hypotheses -/

noncomputable section
namespace FiniteSeries.Rows
open Set Paint
open scoped Classical Pointwise
variable {P G : Type} [Group P] [Group G] {L : Subgroup G} [L.Normal]

/-- All polynomial-growth groups, and all groups that map with torsion-free
kernel to a group with a finite series of cyclic and finite factors. -/
def Candidate (P : Type) [Group P] :=
  (∀ V : Finset P, Growth.Poly V) ∨ OverSeries P

theorem all_finite (π : G →* P) (t : G) (x : L)
    (lf : ∀ S : Set G, S.Finite → S ⊆ L → (↑(Subgroup.closure S) : Set G).Finite)
    (candidate : Candidate P) : (Set.range (orbit π t x)).Finite := by
  rcases candidate with p|s
  · exact orbit_finite π t x lf p
  have tor : Torsion (L.map π) := by
    rintro _ ⟨a,h,rfl⟩
    let H := Subgroup.closure ({a} : Set G)
    let := (lf {a} (Set.finite_singleton a) (Set.singleton_subset_iff.mpr h)).fintype
    let y : H := ⟨a,Subgroup.subset_closure (Set.mem_singleton a)⟩
    exact push_order (π.comp H.subtype) (isOfFinOrder_of_finite y)
  apply (small_over _ tor s).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨_,(move t i x).property,rfl⟩

theorem witnesses {t : G} {a b : L} (s : Sites t a b)
    (lf : ∀ S : Set G, S.Finite → S ⊆ L → (↑(Subgroup.closure S) : Set G).Finite)
    (π : G →* P) (candidate : Candidate P) :
    ∃ c ∈ π.ker, ∃ e ∈ π.ker, Fast t c e := by
  let := (all_finite π t a lf candidate).fintype
  let := (all_finite π t b lf candidate).fintype
  let g (n : ℕ) (x : L) : ↥(Set.range (orbit π t x)) :=
    ⟨_,Set.mem_range_self n⟩
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => (g n a,g n b))
  have aux (i j : ℕ) (l : i < j) (m : (g i a,g i b) = (g j a,g j b)) :
      ∃ c ∈ π.ker, ∃ e ∈ π.ker, Fast t c e := by
    obtain ⟨p,q⟩ := Prod.mk.inj m
    exact ⟨_,(kill (t := t) (x := a) (congrArg Subtype.val p) l.le),_,
      (kill (t := t) (x := b) (congrArg Subtype.val q) l.le),translated s _ (by omega)⟩
  rcases lt_or_gt_of_ne ne with l|l
  · exact aux i j l e
  exact aux j i l e.symm

theorem fails {t : G} {a b : L} (s : Sites t a b)
    (lf : ∀ S : Set G, S.Finite → S ⊆ L → (↑(Subgroup.closure S) : Set G).Finite)
    (π : G →* P) (h : LocallyFinite π) (candidate : Candidate P) :
    ¬ Slow ⊥ π.ker := by
  obtain ⟨_,c,_,e,f⟩ := witnesses s lf π candidate
  exact fast_slow h c e f

def ExcludesTests (G : Type) [Group G] :=
  ∀ (P : Type) [Group P] (π : G →* P), LocallyFinite π → Candidate P →
    ∀ A : Alphabet G, Generates A →
    (¬ Ratio (fun n => (↑(short A π.ker n) : Set G).ncard)) ∧
    ∀ H : ℕ → Subgroup G, (∀ i, (↑(H i) : Set G).Finite) → Monotone H →
      (∀ g ∈ π.ker, ∃ a, g ∈ H a) → Stepwise A H →
      ¬ Ratio (fun n => (↑(H n) : Set G).ncard)

theorem excludes {t : G} {a b : L} (s : Sites t a b)
    (lf : ∀ S : Set G, S.Finite → S ⊆ L → (↑(Subgroup.closure S) : Set G).Finite) :
    ExcludesTests G := by
  intro P _ π loc candidate A g
  have l := fails s lf π loc candidate
  exact ⟨fun r => l (from_ball loc g r),
    fun H fin m ex step r => l (from_stepwise loc g H fin m ex step r)⟩

#print axioms excludes

end FiniteSeries.Rows
