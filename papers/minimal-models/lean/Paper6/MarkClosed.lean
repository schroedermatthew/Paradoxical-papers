import Paper6.MarkRecurrence

/-! # The closed invariant stages and the compact intersection, §§5.3 and 6.3 -/

noncomputable section
namespace Paper6
open Classical Set Topology Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B W : Type} [Group Γ] [MulAction Γ B] [MulAction Γ W]
  {S : Finset Γ} {D : Proper S} {J : ℕ → Shape Γ} {E : ℕ → Set B}
  {R : Readings Γ B W} {A : ℕ → Set W} {n m : ℕ}

/-- Stage n in the ambient flow space. A j is the test that the
pattern holds at 1. No restriction is imposed on later marks. -/
def markLocus (D : Proper S) (J : ℕ → Shape Γ) (E : ℕ → Set B)
    (R : Readings Γ B W) (A : ℕ → Set W) (n : ℕ) : Set W :=
  {y | (∀ i < n, ∀ g ∈ R.mark y i, g ∈ sites Γ E (R.base y) i ∧ g⁻¹ • y ∈ A i) ∧
    Nested J (R.mark y) n ∧ Separated D J (R.mark y) n ∧
    Covers D J (R.mark y) (sites Γ E (R.base y)) n}

theorem markLocus_zero :
    markLocus D J E R A 0 = univ := by
  ext y
  simp [markLocus,Nested,Separated,Covers]

theorem markLocus_mono (h : m ≤ n) : markLocus D J E R A n ⊆ markLocus D J E R A m := by
  rintro y ⟨a,b,c,d⟩
  exact ⟨fun i hi => a i (hi.trans_le h),fun i hi => b i (hi.trans_le h),
    fun i j l hj => c i j l (hj.trans_le h),fun i hi => d i (hi.trans_le h)⟩

theorem markLocus_shift (eb : ∀ (g : Γ) y, R.base (g • y) = g • R.base y)
    (em : ∀ (g : Γ) y i v, v ∈ R.mark (g • y) i ↔ g⁻¹*v ∈ R.mark y i)
    (g : Γ) {y : W} (hy : y ∈ markLocus D J E R A n) :
    g • y ∈ markLocus D J E R A n := by
  have mv {x v : Γ} {i : ℕ} (hx : x ∈ hole J v i) : g⁻¹*x ∈ hole J (g⁻¹*v) i := by
    obtain ⟨u,hu,rfl⟩ := (mem_hole J _ _ _).mp hx
    exact (mem_hole J _ _ _).mpr ⟨_,hu,mul_assoc _ _ _⟩
  obtain ⟨a,b,c,d⟩ := hy
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi v hv
    rw [eb,sites_shift]
    obtain ⟨ad,pat⟩ := a i hi _ ((em _ _ _ _).mp hv)
    exact ⟨ad,by simpa [mul_smul] using pat⟩
  · intro i hi v hv u j e
    rw [em,← mul_assoc]
    exact b i hi _ ((em _ _ _ _).mp hv) _ _ e
  · intro i j le hj v hv w hw ne out x hx z hz
    rw [← D.left g⁻¹]
    apply c _ _ le hj _ ((em _ _ _ _).mp hv) _ ((em _ _ _ _).mp hw) _ _ _ (mv hx) _ (mv hz)
    · exact fun e => ne (Prod.ext (mul_left_cancel (Prod.mk.inj e).1) (Prod.mk.inj e).2)
    · simpa [mul_assoc] using out
  · intro i hi v hv
    rw [eb,sites_shift] at hv
    obtain ⟨u,hu,e⟩ := d i hi _ hv
    rw [← D.left g,mul_inv_cancel_left] at e
    exact ⟨g*u,(em _ _ _ _).mpr (by simpa),e⟩

variable [TopologicalSpace W]

private theorem all_closed {ι : Type} {p : ι → W → Prop}
    (h : ∀ i, IsClosed {w | p i w}) : IsClosed {w | ∀ i, p i w} := by
  simpa only [Set.ofPred_forall] using isClosed_iInter (fun i => h i)

private theorem fixed_closed {q : Prop} {p : W → Prop}
    (h : q → IsClosed {w | p w}) : IsClosed {w | q → p w} := by
  by_cases e : q
  · simpa [e] using h e
  simp [e]

private theorem const_closed (p : Prop) : IsClosed {_w : W | p} := by
  by_cases e : p <;> simp [e]

private theorem imp_closed {q p : W → Prop} (ho : IsOpen {w | q w})
    (hc : IsClosed {w | p w}) : IsClosed {w | q w → p w} := by
  have eq : {w | q w → p w} = {w | q w}ᶜ ∪ {w | p w} := by ext; simp [imp_iff_not_or]
  rw [eq]
  exact ho.isClosed_compl.union hc

private theorem and_closed {p q : W → Prop}
    (hp : IsClosed {w | p w}) (hq : IsClosed {w | q w}) : IsClosed {w | p w ∧ q w} :=
  hp.inter hq

variable [TopologicalSpace B] [ContinuousConstSMul Γ B] [ContinuousConstSMul Γ W]

/-- Closedness of (M1)–(M3). Only (M3) requires a finite disjunction,
over the possible covering centers. -/
theorem markLocus_closed (cb : Continuous R.base) (cm : ∀ i v, IsClopen {w | v ∈ R.mark w i})
    (ce : ∀ i < n, IsClopen (E i)) (ca : ∀ i < n, IsClosed (A i)) :
    IsClosed (markLocus D J E R A n) := by
  have site (i : ℕ) (hi : i < n) (g : Γ) : IsClopen {w | g ∈ sites Γ E (R.base w) i} :=
    (site_test (ce i hi) g).preimage cb
  unfold markLocus Nested Separated Covers
  refine and_closed ?_ (and_closed ?_ (and_closed ?_ ?_))
  · refine all_closed fun i => fixed_closed fun hi => all_closed fun g =>
      imp_closed (cm i g).isOpen (and_closed (site i hi g).isClosed ?_)
    exact (ca i hi).preimage (continuous_const_smul _)
  · exact all_closed fun i => fixed_closed fun _ => all_closed fun g =>
      imp_closed (cm i g).isOpen (all_closed fun u => all_closed fun j =>
        fixed_closed fun _ => (cm j (g*u)).isClosed)
  · refine all_closed fun i => all_closed fun j => fixed_closed fun _ =>
      fixed_closed fun _ => all_closed fun g => imp_closed (cm i g).isOpen
        (all_closed fun u => imp_closed (cm j u).isOpen ?_)
    exact const_closed _
  · refine all_closed fun i => fixed_closed fun hi => all_closed fun v =>
      imp_closed (site i hi v).isOpen ?_
    have eq : {y | ∃ g ∈ R.mark y i, D.d v g ≤ (J i).R} =
        ⋃ g ∈ {g | D.d v g ≤ (J i).R}, {y | g ∈ R.mark y i} := by
      ext y
      simp only [mem_ofPred_eq,mem_iUnion]
      exact ⟨fun ⟨g,h,d⟩ => ⟨g,d,h⟩,fun ⟨g,d,h⟩ => ⟨g,h,d⟩⟩
    rw [eq]
    exact (D.finite v (J i).R).isClosed_biUnion fun g _ => (cm i g).isClosed

end Paper6
