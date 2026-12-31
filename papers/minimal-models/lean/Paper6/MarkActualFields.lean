import Paper6.BoardPattern

/-! # Prescribing the values of incident edges, §7.1

Each mark of sufficient scale determines the entire edge slot, even
when its source lies outside the hole. The same pairwise compatibility
argument works in a finite prefix and in an infinite nested chain. -/

noncomputable section
namespace Paper6.Board
open Classical Set Topology Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F}
  {J : ℕ → Shape Γ} {w : ℕ → P.space} {E : ℕ → Set B}
  {S : Finset Γ} {D : Proper S} {H : MarkSetup D P.readings}
  {t : ℕ → Test Γ B} {n k i j : ℕ} {M : ℕ → Set Γ}

namespace EdgeValues

abbrev Value (F : Format) (k : ℕ) := Icc (-(F.C k : ℤ)) (F.C k : ℤ)

def blank (F : Format) (k : ℕ) : Value F k := ⟨0,by simp⟩

/-- A prescription for a particular slot, stated at the witness. -/
def asks (J : ℕ → Shape Γ) (w : ℕ → P.space) (M : ℕ → Set Γ)
    (k : ℕ) (x : Γ) (s : F.slot k) (i : ℕ) (g : Γ) : Prop :=
  k ≤ i ∧ g ∈ M i ∧ P.touches (J i).B (w i) k (g⁻¹*x) s

def values (J : ℕ → Shape Γ) (w : ℕ → P.space) (M : ℕ → Set Γ)
    (k : ℕ) (x : Γ) (s : F.slot k) : Set (Value F k) :=
  {a | ∃ i g, asks J w M k x s i g ∧ (w i).val.2.2 k (g⁻¹*x) s = a}

/-- The value of the slot before the variable arrows are filled. -/
def initial (J : ℕ → Shape Γ) (w : ℕ → P.space) (M : ℕ → Set Γ)
    (k : ℕ) : Track Γ (Ltr F k) :=
  fun x s => Paper6.Labels.read (blank F k) (values J w M k x s)

/-- The hypotheses used to translate an incident slot. The near condition
on the source follows from one edge of length at most one. -/
structure Transport (H : MarkSetup D P.readings) : Prop where
  copy : H.pat = P.pattern
  short : ∀ b k v s, D.d v (P.endAt b k v s) ≤ 1
  move : ∀ (g : Γ) b k v s, P.endAt (g • b) k (g*v) s = g * P.endAt b k v s
  local_eq : ∀ b A, ∀ c ∈ H.C b A, ∀ x ∈ A, ∀ v, D.d x v ≤ 1 →
    ∀ k s, P.endAt c k v s = P.endAt b k v s

variable {b : B} {x : Γ} {s : F.slot k} {g u : Γ}

/-- A finite support bound at the witness. -/
theorem Transport.near (h : Transport H) (a : asks J w M k x s i g) :
    ∃ v ∈ (J i).B, D.d v (g⁻¹*x) ≤ 1 := by
  rcases a.2.2 with e | e
  · exact ⟨_,e,by rw [D.self]; omega⟩
  exact ⟨_,e,(D.symm _ _).trans_le (h.short _ _ _ _)⟩

theorem Transport.translated (h : Transport H)
    (a : asks J w M k x s i g) (hc : g⁻¹ • b ∈ H.C (w i).val.1.1 (J i).B) :
    x ∈ hole J g i ∨ P.endAt b k x s ∈ hole J g i := by
  obtain ⟨v,hv,le⟩ := h.near a
  rcases a.2.2 with e|e
  · exact .inl ((mem_hole J _ _ _).mpr ⟨_,e,mul_inv_cancel_left _ _⟩)
  refine .inr ((mem_hole J _ _ _).mpr ⟨_,e,?_⟩)
  rw [← h.local_eq _ _ _ hc v hv _ le,← h.move,smul_inv_smul,mul_inv_cancel_left]

/-- It suffices that every present mark has a valid finite prefix through
its own scale. This includes marks in the infinite intersection. -/
structure Valid (H : MarkSetup D P.readings) (J : ℕ → Shape Γ) (E : ℕ → Set B)
    (w : ℕ → P.space) (t : ℕ → Test Γ B) (b : B) (M : ℕ → Set Γ) : Prop where
  adm : ∀ i, M i ⊆ sites Γ E b i
  hist : ∀ i, (M i).Nonempty → H.History J E w t (i+1)
  sep : ∀ i, (M i).Nonempty → Separated D J M (i+1)

theorem valid_finite (hist : H.History J E w t n)
    (adm : ∀ i < n, M i ⊆ sites Γ E b i) (sep : Separated D J M n)
    (empty : ∀ i, n ≤ i → M i = ∅) : Valid H J E w t b M := by
  have lt (i) (hi : (M i).Nonempty) : i < n := lt_of_not_ge fun le =>
    hi.ne_empty (empty i le)
  refine ⟨fun i g hg => adm i (lt i ⟨g,hg⟩) hg,fun i hi => hist.restrict (lt i hi),?_⟩
  exact fun i hi j l jl hl => sep j l jl (hl.trans_le (lt i hi))

theorem valid_limit (hist : ∀ n, H.History J E w t n)
    (adm : ∀ i, M i ⊆ sites Γ E b i) (sep : ∀ n, Separated D J M n) :
    Valid H J E w t b M :=
  ⟨adm,fun _ _ => hist _,fun _ _ => sep _⟩

theorem Valid.transfer_slot (d : Valid H J E w t b M) (h : Transport H)
    (a : asks J w M k x s i g) :
    x ∈ hole J g i ∨ P.endAt b k x s ∈ hole J g i := by
  have hist := d.hist i ⟨g,a.2.1⟩
  exact h.translated a ((hist.entry i (Nat.lt_succ_self _)).subset (d.adm i a.2.1)).1

/-- The two incident holes are equal or one is a listed descendant.
Their witnesses therefore give the same value in the common slot. -/
theorem Valid.compatible (d : Valid H J E w t b M) (h : Transport H)
    (a : asks J w M k x s i g) (c : asks J w M k x s j u) (le : i ≤ j) :
    (w i).val.2.2 k (g⁻¹*x) s = (w j).val.2.2 k (u⁻¹*x) s := by
  by_cases e : (g,i) = (u,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  have hist := d.hist j ⟨u,c.2.1⟩
  have nest : (u⁻¹*g,i) ∈ (J j).inner := by
    have close {r t : Γ} := incident_nested (x := r) (y := t) hist.data.geo (d.sep j ⟨u,c.2.1⟩)
      a.2.1 c.2.1 le (Nat.lt_succ_self _) e
    rcases d.transfer_slot h a with ea|ea <;> rcases d.transfer_slot h c with ec|ec
    · exact close ea ec (by rw [D.self]; omega)
    · exact close ea ec (h.short _ _ _ _)
    · exact close ea ec ((D.symm _ _).trans_le (h.short _ _ _ _))
    exact close ea ec (by rw [D.self]; omega)
  have pat := (hist.child (Nat.lt_succ_self _) nest).2
  rw [h.copy] at pat
  have eq := pat.2 k a.1 (g⁻¹*x) s a.2.2
  change (w j).val.2.2 k ((u⁻¹*g)⁻¹⁻¹*(g⁻¹*x)) s = _ at eq
  rw [inv_inv,mul_assoc,mul_inv_cancel_left] at eq
  exact eq.symm

theorem Valid.unique (d : Valid H J E w t b M) (h : Transport H) :
    (values J w M k x s).Subsingleton := by
  rintro _ ⟨i,g,a,rfl⟩ _ ⟨j,u,c,rfl⟩
  rcases le_total i j with le | le
  · exact d.compatible h a c le
  exact (d.compatible h c a le).symm

/-- All translated prescriptions are honored simultaneously. -/
theorem Valid.prescribed (d : Valid H J E w t b M) (h : Transport H)
    (a : asks J w M k x s i g) :
    initial J w M k x s = (w i).val.2.2 k (g⁻¹*x) s := by
  have mem : (w i).val.2.2 k (g⁻¹*x) s ∈ values J w M k x s := ⟨i,g,a,rfl⟩
  have ne := Set.nonempty_of_mem mem
  simp only [initial,Paper6.Labels.read,dite_eq_left ne]
  exact d.unique h ne.choose_spec mem

theorem Valid.copy (d : Valid H J E w t b M) (h : Transport H)
    (ki : k ≤ i) (hg : g ∈ M i) (v : Γ) (s : F.slot k)
    (touch : P.touches (J i).B (w i) k v s) :
    initial J w M k (g*v) s = (w i).val.2.2 k v s := by
  have e : asks J w M k (g*v) s i g := ⟨ki,hg,by rwa [inv_mul_cancel_left]⟩
  rw [d.prescribed h e,inv_mul_cancel_left]

/-- A slot whose two endpoints are unprotected initially has value zero. -/
theorem Valid.off (d : Valid H J E w t b M) (h : Transport H)
    (src : x ∉ ⋃ n, protectedAt J M k n)
    (dst : P.endAt b k x s ∉ ⋃ n, protectedAt J M k n) :
    initial J w M k x s = blank F k := by
  have no : ¬ (values J w M k x s).Nonempty := by
    rintro ⟨_,i,g,a,_⟩
    rcases d.transfer_slot h a with e|e
    · exact src (mem_iUnion.mpr ⟨i+1,i,a.1,Nat.lt_succ_self _,g,a.2.1,e⟩)
    exact dst (mem_iUnion.mpr ⟨i+1,i,a.1,Nat.lt_succ_self _,g,a.2.1,e⟩)
  simp [initial,Paper6.Labels.read,no]

/-- Equivariance of the incident prescriptions holds before any filling. -/
theorem shifted {N : ℕ → Set Γ} (J : ℕ → Shape Γ) (w : ℕ → P.space)
    (k : ℕ) (g : Γ) (hm : ∀ i v, v ∈ N i ↔ g⁻¹*v ∈ M i) :
    initial J w N k = g • initial J w M k := by
  funext x s
  change initial J w N k x s = initial J w M k (g⁻¹*x) s
  apply congrArg (Paper6.Labels.read (blank F k))
  ext a
  constructor
  · rintro ⟨i,u,⟨ki,hu,e⟩,ha⟩
    exact ⟨i,g⁻¹*u,⟨ki,(hm _ _).mp hu,by simpa [mul_assoc]⟩,by simpa [mul_assoc]⟩
  rintro ⟨i,u,⟨ki,hu,e⟩,ha⟩
  exact ⟨i,g*u,⟨ki,(hm _ _).mpr (by simpa),by simpa [mul_assoc]⟩,by simpa [mul_assoc]⟩

end EdgeValues
end Paper6.Board
