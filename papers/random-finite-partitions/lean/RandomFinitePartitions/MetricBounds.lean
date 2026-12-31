import RandomFinitePartitions.General
import RandomFinitePartitions.Graph
import RandomFinitePartitions.Optima

open RandomFinitePartitions OccasionalBounds MeasureTheory Set
open scoped Classical
namespace RandomFinitePartitions.Results
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}

-- A ball of budget n+1 lies in at most n+2 balls of budget n.
theorem uniformGeometry (D : Listing E) : UniformBalls D.geometry := by
  intro n
  induction n with
  | zero =>
    refine ⟨1,one_pos,fun x => ?_⟩
    exact (Set.ncard_le_one (D.geometry.finite _ _)).mpr fun y hy z hz =>
      (D.geometry.zero x y hy).symm.trans (D.geometry.zero x z hz)
  | succ n ih =>
    obtain ⟨M,p,b⟩ := ih
    refine ⟨(n+2)*M,by positivity,fun x => ?_⟩
    let T := insert x ((Finset.range (n+1)).image (D.atIndex x))
    let A (z : X) := (D.geometry.finite n z).toFinset
    have sub : D.geometry.W (n+1) x ⊆ (↑(T.biUnion A) : Set X) := by
      intro z hz
      apply Finset.mem_biUnion.mpr
      rcases (Paths.Reach.unfold_ball D _ _ _).mp hz with eq|⟨r,y,_,_,⟨i,hi,eq⟩,_,tail⟩
      · exact ⟨x,Finset.mem_insert_self ..,(D.geometry.finite n x).mem_toFinset.mpr
          (eq ▸ D.geometry.self n x)⟩
      exact ⟨y,Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i,Finset.mem_range.mpr (by omega),eq⟩),(D.geometry.finite n y).mem_toFinset.mpr
          (D.geometry.mono (Nat.le_of_lt_succ r.isLt) tail)⟩
    have size : T.card ≤ n+2 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        (Finset.card_image_le.trans (Finset.card_range _).le))
    refine (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => M)
      (fun i _ => ?_)).trans ?_)
    · exact (Set.ncard_eq_toFinset_card _ (D.geometry.finite n i)).symm.le.trans (b i)
    · rw [Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ size

theorem chooseGeometry (h : CountableBorel E) : ∃ B : Geometry E, UniformBalls B := by
  obtain ⟨D⟩ := h.listed
  exact ⟨D.geometry,uniformGeometry D⟩

end RandomFinitePartitions.Results

open RandomFinitePartitions RandomFinitePartitions.Fixed OccasionalBounds
open Set
namespace RandomFinitePartitions.Results

private theorem infimum (A : ℕ → ℝ → Prop) (e : ∀ s, ∃ t, A s t)
    (p : ∀ s t, A s t → 0 ≤ t) :
    (∀ ε : ℝ, 0 < ε → ∃ S t, t < ε ∧ A S t) ↔ (⨅ S, opt (A S)) = 0 := by
  have lower (s : ℕ) : 0 ≤ opt (A s) := nonneg (p s) (e s).choose_spec
  have h : BddBelow (Set.range (fun s => opt (A s))) :=
    ⟨0,by rintro _ ⟨s,rfl⟩; exact lower s⟩
  constructor
  · intro approx
    refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (le_ciInf lower)
    obtain ⟨s,t,u,v⟩ := approx ε he
    exact (ciInf_le h s).trans ((below (p s) v).trans (by simpa using u.le))
  intro zero ε he
  by_contra! no
  apply he.not_ge
  rw [← zero]
  apply le_ciInf
  intro s
  apply le_csInf (show {t | A s t}.Nonempty from e s)
  exact fun t ht => le_of_not_gt fun lt => no s t lt ht

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}

theorem propertyInf (B : Geometry E) :
    PropertyA B ↔ (⨅ S, opt (Rows B 1 S univ)) = 0 :=
  infimum (fun s => Rows B 1 s univ)
    (fun s => ⟨2,Fixed.restrict B 1 s univ 2 (dirac B 1 s)⟩) (fun _ _ h => h.1)

theorem uniformInf (B : Geometry E) :
    UniformAmenable B ↔ (⨅ S, opt (BorelRows B 1 S)) = 0 :=
  infimum (fun s => BorelRows B 1 s) (fun s => ⟨2,dirac B 1 s⟩) (fun _ _ h => h.1)
end RandomFinitePartitions.Results
