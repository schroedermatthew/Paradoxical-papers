import Paper6.MarkActualPartial
import Paper6.Locus

/-! # Regularity of the incident values in §7.1

At a finite stage a bounded window decides a slot. At the limit the
first mark prescribing a slot suffices. Every other mark prescribing it
gives the same value. -/

noncomputable section
namespace Paper6.Board
open Classical Set Topology Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F}
  {J : ℕ → Shape Γ} {w : ℕ → P.space} {E : ℕ → Set B}
  {S : Finset Γ} {D : Proper S} {H : MarkSetup D P.readings}
  {t : ℕ → Test Γ B} {n k i j : ℕ} {M : ℕ → Set Γ}

namespace EdgeValues
variable {X : Type} [TopologicalSpace X] {N : X → ℕ → Set Γ} {base : X → B}
  {x : Γ} {s : F.slot k} {b : B} {g : Γ}

/-- From the first protecting scale one can already read the final value. -/
theorem Valid.first (d : Valid H J E w t b M) (h : Transport H)
    (ne : (values J w M k x s).Nonempty) :
    ∃ i g, asks J w M k x s i g ∧ (∀ j < i, ∀ u, ¬ asks J w M k x s j u) ∧
      initial J w M k x s = (w i).val.2.2 k (g⁻¹*x) s := by
  obtain ⟨_,i,g,a,_⟩ := ne
  have e : ∃ j u, asks J w M k x s j u := ⟨i,g,a⟩
  obtain ⟨u,hu⟩ := Nat.find_spec e
  exact ⟨_,u,hu,fun _ lt v hv => Nat.find_min e lt ⟨v,hv⟩,d.prescribed h hu⟩

/-- Membership of a site in the full protected set is open in the marks. -/
theorem protected_open (cm : ∀ i v, IsClopen {y | v ∈ N y i}) (J : ℕ → Shape Γ)
    (k : ℕ) (v : Γ) :
    IsOpen {y | v ∈ ⋃ m, protectedAt J (N y) k m} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨m,i,ki,hi,g,hg,hv⟩ := mem_iUnion.mp hy
  exact Filter.mem_of_superset ((cm i g).isOpen.mem_nhds hg)
    (fun _ a => mem_iUnion.mpr ⟨m,i,ki,hi,g,a,hv⟩)

theorem values_open (cm : ∀ i v, IsClopen {y | v ∈ N y i})
    (J : ℕ → Shape Γ) (w : ℕ → P.space) (k : ℕ) (x : Γ) (s : F.slot k)
    (U : Set (Value F k)) : IsOpen {y | (values J w (N y) k x s ∩ U).Nonempty} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨a,⟨i,g,⟨ki,hg,e⟩,ha⟩,hU⟩
  exact Filter.mem_of_superset ((cm i g).isOpen.mem_nhds hg)
    (fun _ hv => ⟨a,⟨i,g,⟨ki,hv,e⟩,ha⟩,hU⟩)

/-- The preimage of any set is the union of those inputs where a mark
gives a value in that set, and, if zero qualifies, the unprescribed inputs. -/
theorem measurable [MeasurableSpace X] [BorelSpace X]
    (h : Transport H) (d : ∀ y, Valid H J E w t (base y) (N y))
    (cm : ∀ i v, IsClopen {y | v ∈ N y i}) (k : ℕ) (x : Γ) (s : F.slot k) :
    Measurable (fun y => initial J w (N y) k x s) := by
  intro U _
  let V := fun y => values J w (N y) k x s
  have eq : (fun y => initial J w (N y) k x s) ⁻¹' U =
      {y | (V y ∩ U).Nonempty} ∪ ({y | (V y ∩ univ).Nonempty}ᶜ ∩
        { _y : X | blank F k ∈ U }) := by
    ext y
    simp only [mem_preimage,mem_union,mem_compl_iff,mem_inter_iff,mem_ofPred_eq,inter_univ]
    by_cases ne : (V y).Nonempty
    · obtain ⟨i,g,a,_,e⟩ := (d y).first h ne
      rw [e]
      refine ⟨fun he => .inl ⟨_,⟨i,g,a,rfl⟩,he⟩,?_⟩
      rintro (⟨_,⟨j,u,c,rfl⟩,hu⟩|⟨hn,_⟩)
      · rwa [← e,(d y).prescribed h c]
      exact (hn ne).elim
    have zero : initial J w (N y) k x s = blank F k := by
      simp only [initial,Paper6.Labels.read]
      exact dite_eq_right ne
    rw [zero]
    exact ⟨fun he => .inr ⟨ne,he⟩,fun he =>
      he.elim (fun ⟨a,ha,_⟩ => (ne ⟨a,ha⟩).elim) And.right⟩
  rw [eq]
  refine (values_open cm _ _ _ _ _ U).measurableSet.union
    ((values_open cm _ _ _ _ _ univ).measurableSet.compl.inter ?_)
  by_cases hu : blank F k ∈ U <;> simp [hu]

/-- For an incident slot the center is close even when its source does
not lie in the hole. -/
theorem Transport.close (h : Transport H) (geo : Geometry D J n)
    (a : asks J w M k x s i g) (hi : i < n) : D.d g x ≤ span J n + 1 := by
  obtain ⟨v,hv,near⟩ := h.near a
  have e := D.triangle 1 v (g⁻¹*x)
  have d := geo.diam _ hi 1 (geo.one _ hi) v hv
  have := span_le J hi
  rw [← D.left g, mul_inv_cancel_left, mul_one] at e
  omega

/-- Continuity of each finite-stage flow coordinate, including the
choice to set unprescribed coordinates to zero. -/
theorem continuous (h : Transport H) (geo : Geometry D J n)
    (cm : ∀ i v, IsClopen {y | v ∈ N y i}) (empty : ∀ y i, n ≤ i → N y i = ∅)
    (w : ℕ → P.space) (k : ℕ) :
    Continuous (fun y => initial J w (N y) k) := by
  let A : X → Set (Mark Γ) := fun y => {p | p.1 ∈ N y p.2}
  have ca (p : Mark Γ) : IsClopen {y | p ∈ A y} := cm _ _
  have lt {i g y} (hg : g ∈ N y i) : i < n :=
    lt_of_not_ge fun le => (Set.nonempty_of_mem hg).ne_empty (empty y i le)
  refine continuous_pi fun v => continuous_pi fun s => continuous_iff_continuousAt.mpr ?_
  intro y
  apply ContinuousAt.congr (f := fun _ => initial J w (N y) k v s) continuousAt_const
  filter_upwards [near_eq D ca y v (span J n + 1) n] with z eq
  apply congrArg (Paper6.Labels.read (blank F k))
  ext a
  constructor
  · rintro ⟨i,g,b,ha⟩
    have hi := lt b.2.1
    exact ⟨i,g,⟨b.1,(eq (g,i) hi (h.close geo b hi)).mpr b.2.1,b.2.2⟩,ha⟩
  rintro ⟨i,g,b,ha⟩
  have hi := lt b.2.1
  exact ⟨i,g,⟨b.1,(eq (g,i) hi (h.close geo b hi)).mp b.2.1,b.2.2⟩,ha⟩

/-- For all actual stages, apply (14) after translating the count at the
center. Each occurrence has the bound supplied by its own entry. -/
theorem Valid.incident (d : Valid H J E w t b M)
    (move : ∀ (g : Γ) b v x, (H.G b).mult v x = (H.G (g • b)).mult (g*v) (g*x))
    (k : ℕ) :
    (H.G b).Good (H.η - 2*H.h) (⋃ n, protectedAt J M k n) ∧
      Incident (H.G b) (⋃ n, protectedAt J M k n) H.h := by
  have each (i : ℕ) (g : Γ) (hg : g ∈ M i) : Incident (H.G b) (hole J g i) H.h := by
    have hc := ((d.hist i ⟨g,hg⟩).entry i (Nat.lt_succ_self _)).incident _ (d.adm i hg)
    intro x hx
    have out : g⁻¹*x ∉ (J i).B := fun e =>
      hx ((mem_hole J _ _ _).mpr ⟨_,e,mul_inv_cancel_left _ _⟩)
    refine le_trans ?_ (hc _ out)
    rw [EdgeCounts.into_finset,EdgeCounts.into_finset]
    apply le_of_eq
    unfold hole copySet
    rw [Finset.sum_image (mul_right_injective g).injOn]
    apply Finset.sum_congr rfl
    intro v _
    simpa using move g⁻¹ b x (g*v)
  apply protected14_limit k (H.he _)
  intro n
  by_cases ne : ∃ i < n, (M i).Nonempty
  · let A := (Finset.range n).filter fun i => (M i).Nonempty
    obtain ⟨j,hj,hj'⟩ := ne
    have ha : A.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hj'⟩⟩
    let i := A.max' ha
    obtain ⟨lt,hi⟩ := Finset.mem_filter.mp (A.max'_mem ha)
    have eq : protectedAt J M k n = protectedAt J M k (i+1) := by
      ext x
      constructor
      · rintro ⟨u,ku,hu,g,hg,e⟩
        have au : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu,g,hg⟩
        exact ⟨u,ku,Nat.lt_succ_of_le (A.le_max' _ au),g,hg,e⟩
      rintro ⟨u,ku,hu,g,hg,e⟩
      exact ⟨u,ku,hu.trans_le (Finset.mem_range.mp lt),g,hg,e⟩
    rw [eq]
    exact (protected14 (d.hist i hi).data.geo (d.sep i hi) (H.he _)
      (fun i _ => each i) k).2.1
  have empty : protectedAt J M k n = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨i,_,hi,g,hg,_⟩
    exact ne ⟨i,hi,g,hg⟩
  rw [empty]
  intro x _
  simp [EdgeCounts.into]

omit [TopologicalSpace X] in
/-- The test for the root after translation is the original site test. -/
theorem protected_iff [MulAction Γ X]
    (eqv : ∀ (g : Γ) y i v, v ∈ N (g • y) i ↔ g⁻¹ * v ∈ N y i)
    (J : ℕ → Shape Γ) (k : ℕ) (y : X) (v : Γ) :
    v⁻¹ • y ∈ protectedSites J N (k,1) ↔ v ∈ ⋃ n, protectedAt J (N y) k n := by
  constructor
  · intro e
    obtain ⟨n,hn⟩ := mem_iUnion.mp e
    have e := shift_protected (J := J) eqv v (v⁻¹ • y) k n v (by simpa using hn)
    exact mem_iUnion.mpr ⟨n,by simpa using e⟩
  intro e
  obtain ⟨n,hn⟩ := mem_iUnion.mp e
  exact mem_iUnion.mpr ⟨n,shift_protected eqv v⁻¹ y k n 1 (by simpa)⟩

/-- At a finite stage only finitely many centers can cover the root. -/
theorem protected_clopen (cm : ∀ i v, IsClopen {y | v ∈ N y i})
    (empty : ∀ y i, n ≤ i → N y i = ∅) (J : ℕ → Shape Γ) (k : ℕ) :
    IsClopen (protectedSites J N (k,1)) := by
  have eq : protectedSites J N (k,1) =
      ⋃ i ∈ (Finset.range n).filter (k ≤ ·), ⋃ v ∈ (J i).B, {y | v⁻¹ ∈ N y i} := by
    ext y
    change 1 ∈ ⋃ m, protectedAt J (N y) k m ↔ _
    rw [finite_union (empty y)]
    simp only [mem_iUnion,mem_ofPred_eq,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨i,ki,hi,g,hg,e⟩
      obtain ⟨v,hv,e⟩ := (mem_hole _ _ _ _).mp e
      exact ⟨i,⟨hi,ki⟩,v,hv,by rwa [← eq_inv_of_mul_eq_one_left e]⟩
    rintro ⟨i,⟨hi,ki⟩,v,hv,h⟩
    exact ⟨i,ki,hi,v⁻¹,h,(mem_hole _ _ _ _).mpr ⟨v,hv,inv_mul_cancel _⟩⟩
  rw [eq]
  exact isClopen_biUnion_finset fun _ _ => isClopen_biUnion_finset fun _ _ => cm _ _

end EdgeValues
end Paper6.Board
