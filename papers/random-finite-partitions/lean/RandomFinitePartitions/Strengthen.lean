import RandomFinitePartitions.Results
import OccasionalBounds.Paths

/-! # §§2.3 and 4. Additional conclusions of Theorem A and listed relations -/

open Set MeasureTheory OccasionalBounds
open scoped unitInterval Classical
noncomputable section
namespace RandomFinitePartitions.Results

variable {X : Type} [MeasurableSpace X] {E : Setoid X}
variable [StandardBorelSpace X] {B : Geometry E}

theorem whole_ball (u : UniformBalls B) (a : UAmenable B) (r : ℕ) (hr : 0 < r)
    {ε : ℝ} (e : 0 < ε) : ∃ J : Random E I,
    (∀ x, volume.real (J.miss B r x) ≤ ε) ∧
    (∀ x, ∃ F : Set X, F.Finite ∧ ∀ ω y, (J.part ω).r x y → y ∈ F) ∧
    ∀ x, ∃ n, ∀ ω v, (∀ i < n, Coupling.Coins.bit ω i = Coupling.Coins.bit v i) →
      ∀ y, (J.part ω).r x y ↔ (J.part v).r x y := by
  obtain ⟨M,hM,b⟩ := u r
  have mp : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have d := div_pos e mp
  obtain ⟨p,small⟩ := a r hr _ (half_pos d)
  let s : Source := { Ω := I, μ := volume }
  obtain ⟨J,k,f,t⟩ := lemma1 B s (fun _ => p) (p.test.comp measurable_snd) r (half_pos d)
  let z : s.Ω := (0:I)
  let K := J.pull ((measurable_const (a := z)).prodMk (measurable_id (α := I)))
  refine ⟨K,?_,f z,t z⟩
  intro x
  have pair (y) (w : y ∈ B.W r x) : K.sep volume x y ≤ ε/M :=
    (k z x y w).trans (by linarith [phi_le (p.defect_nonneg x y),small x y w])
  have le : ((B.W r x).ncard : ℝ) ≤ M := by exact_mod_cast b x
  exact (K.ball_bound volume B r x pair).trans
    ((mul_le_mul_of_nonneg_right le d.le).trans (mul_div_cancel₀ _ mp.ne').le)

theorem increasing_envelopes (u : UniformBalls B) (a : UAmenable B) :
    ∃ J : ℕ → Random E I, BallSequence B volume J ∧
      ∀ n x, ∃ F : Set X, F.Finite ∧ ∀ ω y, ((J n).part ω).r x y → y ∈ F := by
  choose K h f _ using fun n : ℕ => whole_ball u a (n+1) (Nat.succ_pos _) (err_pos (n+1))
  refine ⟨tail K,⟨tail_increasing _,?_⟩,?_⟩
  · intro n x
    apply union_bound volume (fun j => (K (n+j)).miss B (n+j+1) x) _ n (fun j => h _ _)
    rintro ω ⟨y,hy,k⟩
    change ¬ ∀ i, n ≤ i → ((K i).part ω).r x y at k
    push Not at k
    obtain ⟨i,l,k⟩ := k
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    exact mem_iUnion.mpr ⟨j,y,B.mono (by omega) hy,k⟩
  intro n x
  obtain ⟨F,b,c⟩ := f n x
  exact ⟨F,b,fun ω y e => c ω y (e n le_rfl)⟩

theorem listed (D : Listing E) :
    (Amenable E ↔ FreeStages E) ∧ (JoinedStages E ↔ Amenable E ∧ AllBounds E) ∧
    ((Amenable E ∧ AllBounds E) ↔ OneBound D.geometry) :=
  ⟨proposition4 D.geometry,theoremC D.geometry⟩

#print axioms increasing_envelopes
#print axioms listed

end RandomFinitePartitions.Results
