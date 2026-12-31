import Paper6.MarkGreedy

/-! # Compatible prescriptions and the continuous labels, §§6.3 and 7.1 -/

noncomputable section
namespace Paper6
open Classical Finset Filter Topology Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B L : Type} [Group Γ] {S : Finset Γ} {D : Proper S}
  {J : ℕ → Shape Γ} {M : ℕ → Set Γ} {i j k n : ℕ}

/-- Two different marks prescribing the same site or incident edge
must be nested. This argument also applies to a pair in the limit. -/
theorem incident_nested (hr : Geometry D J n) (hs : Separated D J M n)
    {g h x y : Γ} (hg : g ∈ M i) (hh : h ∈ M j) (le : i ≤ j) (lt : j < n)
    (ne : (g,i) ≠ (h,j)) (hx : x ∈ hole J g i) (hy : y ∈ hole J h j)
    (d : D.d x y ≤ 1) : (h⁻¹*g,i) ∈ (J j).inner := by
  by_contra hn
  have := hs i j le lt g hg h hh ne hn x hx y hy
  have := hr.gap i (le.trans_lt lt)
  omega

/-- For an incident edge the larger pattern is read from its witness.
The witness obeys every smaller mark in the list. -/
theorem compatible_edge {V : Type} (hr : Geometry D J n) (hs : Separated D J M n)
    (prescribe : Γ → ℕ → V) (witness : Γ → ℕ → V)
    {g h x y : Γ} (hg : g ∈ M i) (hh : h ∈ M j) (le : i ≤ j) (lt : j < n)
    (hx : x ∈ hole J g i) (hy : y ∈ hole J h j) (d : D.d x y ≤ 1)
    (copied : prescribe h j = witness h j)
    (obeys : (h⁻¹*g,i) ∈ (J j).inner → witness h j = prescribe g i) :
    prescribe g i = prescribe h j := by
  by_cases eq : (g,i) = (h,j)
  · rw [(Prod.mk.inj eq).1,(Prod.mk.inj eq).2]
  exact ((copied.trans (obeys (incident_nested hr hs hg hh le lt eq hx hy d)))).symm

namespace Labels

/-- The values of all labels in the translated patterns on the given
row and site. Full sequences are allowed as values. -/
def values (J : ℕ → Shape Γ) (M : ℕ → Set Γ) (P : ℕ → ℕ → Γ → L)
    (n k : ℕ) (v : Γ) : Set L :=
  {z | ∃ i, k ≤ i ∧ i < n ∧ ∃ g ∈ M i, ∃ u ∈ (J i).B, g*u = v ∧ P i k u = z}

def read (zero : L) (V : Set L) : L :=
  if h : V.Nonempty then h.choose else zero

variable {P : ℕ → ℕ → Γ → L} {v : Γ}

/-- The prescription on a listed mark is its witness's value. -/
def Consistent (J : ℕ → Shape Γ) (P : ℕ → ℕ → Γ → L) (n : ℕ) : Prop :=
  ∀ j < n, ∀ u i, (u,i) ∈ (J j).inner → ∀ k ≤ i, ∀ x ∈ (J i).B,
    P j k (u*x) = P i k x

theorem unique (hr : Geometry D J n) (hs : Separated D J M n) (hp : Consistent J P n) :
    (values J M P n k v).Subsingleton := by
  have eq {i j : ℕ} (le : i ≤ j) (hk : k ≤ i) (hj : j < n)
      {g h u w : Γ} (hg : g ∈ M i) (hh : h ∈ M j)
      (hu : u ∈ (J i).B) (hw : w ∈ (J j).B) (a : g*u = v) (b : h*w = v) :
      P i k u = P j k w := by
    by_cases e : (g,i) = (h,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [mul_left_cancel (a.trans b.symm)]
    have sub := incident_nested hr hs hg hh le hj e
      ((mem_hole J _ _ _).mpr ⟨u,hu,a⟩) ((mem_hole J _ _ _).mpr ⟨w,hw,b⟩)
      (by rw [D.self]; omega)
    have id : h⁻¹*g*u = w := by rw [mul_assoc,a,← b,inv_mul_cancel_left]
    simpa only [id] using (hp _ hj _ _ sub k hk u hu).symm
  rintro _ ⟨i,ki,hi,g,hg,u,hu,a,rfl⟩ _ ⟨j,kj,hj,h,hh,w,hw,b,rfl⟩
  rcases le_total i j with le|le
  · exact eq le ki hj hg hh hu hw a b
  exact (eq le kj hi hh hg hw hu b a).symm

theorem prescribed (zero : L) (hr : Geometry D J n) (hs : Separated D J M n)
    (hp : Consistent J P n) (hk : k ≤ i) (hi : i < n) {g u : Γ}
    (hg : g ∈ M i) (hu : u ∈ (J i).B) :
    read zero (values J M P n k (g*u)) = P i k u := by
  have mem : P i k u ∈ values J M P n k (g*u) := ⟨i,hk,hi,g,hg,u,hu,rfl,rfl⟩
  have ne := Set.nonempty_of_mem mem
  simp [read,ne]
  exact unique hr hs hp ne.choose_spec mem

theorem unprotected (zero : L) (P : ℕ → ℕ → Γ → L) (hv : v ∉ protectedAt J M k n) :
    read zero (values J M P n k v) = zero := by
  have hn : ¬ (values J M P n k v).Nonempty := by
    rintro ⟨_,i,ki,hi,g,hg,u,hu,a,_⟩
    exact hv ⟨i,ki,hi,g,hg,(mem_hole J _ _ _).mpr ⟨u,hu,a⟩⟩
  simp [read,hn]


/-- At finite stages all possible prescriptions are decided in a
bounded window. Hence the labels vary continuously, even for an
infinite alphabet such as the space of binary sequences. -/
theorem continuous [TopologicalSpace B] [TopologicalSpace L]
    (zero : L) (hr : Geometry D J n) (P : ℕ → ℕ → Γ → L)
    (F : B → ℕ → Set Γ) (cf : ∀ i g, IsClopen {b | g ∈ F b i}) (k : ℕ) (v : Γ) :
    Continuous fun b => read zero (values J (F b) P n k v) := by
  let A : B → Set (Mark Γ) := fun b => {p | p.1 ∈ F b p.2}
  have ca (p : Mark Γ) : IsClopen {b | p ∈ A b} := cf _ _
  let r := (range n).sup fun t => (J t).diam
  have bound (i : ℕ) (hi : i < n) (g u : Γ) (hu : u ∈ (J i).B) (e : g*u = v) :
      D.d g v ≤ r :=
    (hr.rad hi ((mem_hole J _ _ _).mpr ⟨u,hu,e⟩)).trans
      (le_sup (f := fun t => (J t).diam) (mem_range.mpr hi))
  apply continuous_iff_continuousAt.mpr
  intro b
  apply ContinuousAt.congr (f := fun _ => read zero (values J (F b) P n k v)) continuousAt_const
  filter_upwards [near_eq D ca b v r n] with c eq
  apply congrArg (read zero)
  ext z
  constructor
  · rintro ⟨i,hk,hi,g,hg,u,hu,e,p⟩
    exact ⟨i,hk,hi,g,(eq (g,i) hi (bound i hi g u hu e)).mpr hg,u,hu,e,p⟩
  · rintro ⟨i,hk,hi,g,hg,u,hu,e,p⟩
    exact ⟨i,hk,hi,g,(eq (g,i) hi (bound i hi g u hu e)).mp hg,u,hu,e,p⟩

theorem equivariant [MulAction Γ B] (zero : L) (J : ℕ → Shape Γ)
    (P : ℕ → ℕ → Γ → L) (F : B → ℕ → Set Γ)
    (ef : ∀ (g : Γ) b i v, v ∈ F (g • b) i ↔ g⁻¹*v ∈ F b i)
    (n : ℕ) (g : Γ) (b : B) (k : ℕ) (v : Γ) :
    read zero (values J (F (g • b)) P n k (g*v)) = read zero (values J (F b) P n k v) := by
  apply congrArg (read zero)
  ext z
  constructor
  · rintro ⟨i,hk,hi,h,hh,u,hu,e,p⟩
    exact ⟨i,hk,hi,g⁻¹*h,(ef _ _ _ _).mp hh,u,hu,by rw [mul_assoc,e,inv_mul_cancel_left],p⟩
  · rintro ⟨i,hk,hi,h,hh,u,hu,e,p⟩
    exact ⟨i,hk,hi,g*h,(ef _ _ _ _).mpr (by simpa),u,hu,by rw [mul_assoc,e],p⟩

/-- The whole labeling, with the equivariance and continuity needed
in (17). Labels above the stage remain at the distinguished value. -/
theorem choose [MulAction Γ B] [TopologicalSpace B] [TopologicalSpace L]
    [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B] [ContinuousConstSMul Γ B]
    {E : ℕ → Set B} (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J n)
    (hL : ListData D J E n) (he : ∀ j < n, IsClopen (E j))
    (zero : L) (hp : Consistent J P n) :
    ∃ (F : B → ℕ → Set Γ) (c : B → ℕ → Γ → L),
      (∀ b, (∀ i < n, F b i ⊆ sites Γ E b i) ∧ Nested J (F b) n ∧
        Separated D J (F b) n ∧ Covers D J (F b) (sites Γ E b) n) ∧
      (∀ (g : Γ) b i v, v ∈ F (g • b) i ↔ g⁻¹*v ∈ F b i) ∧
      (∀ i v, IsClopen {b | v ∈ F b i}) ∧ (∀ b i, n ≤ i → F b i = ∅) ∧
      Continuous c ∧ (∀ (g : Γ) b k v, c (g • b) k (g*v) = c b k v) ∧
      (∀ b i, i < n → ∀ g ∈ F b i, ∀ k ≤ i, ∀ u ∈ (J i).B, c b k (g*u) = P i k u) ∧
      ∀ b k v, v ∉ protectedAt J (F b) k n → c b k v = zero := by
  obtain ⟨F,valid,ef,cf,empty⟩ := marks17 hf hr hL he
  refine ⟨F,fun b k v => read zero (values J (F b) P n k v),valid,ef,cf,empty,
    continuous_pi fun k => continuous_pi (continuous zero hr P F cf k),
    equivariant zero J P F ef n,?_,?_⟩
  · exact fun b _ hi _ hg _ hk _ hu => prescribed zero hr (valid b).2.2.1 hp hk hi hg hu
  exact fun _ _ _ hv => unprotected zero P hv

end Labels

end Paper6
