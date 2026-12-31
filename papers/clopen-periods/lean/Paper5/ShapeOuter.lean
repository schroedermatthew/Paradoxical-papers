import Paper5.ShapeMarks

/-! # Outer marks and their unions (§12.1) -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset

variable {G : Type} [Group G] {S : Finset G} {D : Proper S}
  {J : ℕ → Shape G} {M : ℕ → Set G} {n i j : ℕ} {C l η : ℝ}

theorem center_mem (hr : Ready D J C l n) (i : ℕ) (hi : i < n) (g : G) :
    g ∈ hole J g i := (mem_hole J _ _ _).mpr ⟨1,hr.one i hi,mul_one _⟩

theorem inside_sub (hr : Ready D J C l n) {g h : G}
    (hj : j < n) (e : (h⁻¹*g,i) ∈ (J j).inner) : hole J g i ⊆ hole J h j := by
  simpa using copy_subset J (g := h) (hr.inner j hj _ _ e).2.1

def Outer (J : ℕ → Shape G) (M : ℕ → Set G) (n i : ℕ) (g : G) : Prop :=
  i < n ∧ g ∈ M i ∧ ∀ j < n, ∀ h ∈ M j, (h⁻¹*g,i) ∉ (J j).inner

theorem outer_far (hm : Marked D J M n) {g h : G}
    (hg : Outer J M n i g) (hh : Outer J M n j h) (le : i ≤ j) (ne : (g,i) ≠ (h,j)) :
    ∀ x ∈ hole J g i, ∀ y ∈ hole J h j, (J i).L < D.d x y :=
  hm.far i j le hh.1 _ hg.2.1 _ hh.2.1 ne (hg.2.2 _ hh.1 _ hh.2.1)

theorem outer_unique (hm : Marked D J M n) {g h x : G}
    (hg : Outer J M n i g) (hh : Outer J M n j h)
    (hx : x ∈ hole J g i) (hy : x ∈ hole J h j) : (g,i) = (h,j) := by
  by_contra ne
  rcases le_total i j with le|le
  · have := outer_far hm hg hh le ne x hx x hy
    rw [D.self] at this
    omega
  · have := outer_far hm hh hg le (Ne.symm ne) x hy x hx
    rw [D.self] at this
    omega

/-- Take the largest marked scale whose hole contains the given center.
The separation rule then forces containment of the entire smaller hole. -/
theorem outer_exists (hr : Ready D J C l n) (hm : Marked D J M n) {g : G}
    (hi : i < n) (hg : g ∈ M i) :
    ∃ j h, Outer J M n j h ∧ ((g,i) = (h,j) ∨ (h⁻¹*g,i) ∈ (J j).inner) ∧
      hole J g i ⊆ hole J h j := by
  let F := (range n).filter fun j => ∃ h ∈ M j, g ∈ hole J h j
  have hgi := center_mem hr i hi g
  have hi' : i ∈ F := mem_filter.mpr ⟨mem_range.mpr hi,g,hg,hgi⟩
  have hn : F.Nonempty := ⟨i,hi'⟩
  let j := F.max' hn
  obtain ⟨hj,h,hh,he⟩ := mem_filter.mp (F.max'_mem hn)
  have hj' : j < n := mem_range.mp hj
  have le : i ≤ j := F.le_max' _ hi'
  have out : Outer J M n j h := by
    refine ⟨hj',hh,fun t ht u hu e => ?_⟩
    have mem : t ∈ F := mem_filter.mpr ⟨mem_range.mpr ht,u,hu,inside_sub hr ht e he⟩
    exact (not_lt_of_ge (show t ≤ j from F.le_max' _ mem)) (hr.inner t ht _ _ e).1
  refine ⟨j,h,out,?_⟩
  by_cases eq : (g,i) = (h,j)
  · exact ⟨.inl eq,by rw [(Prod.mk.inj eq).1,(Prod.mk.inj eq).2]⟩
  have e : (h⁻¹*g,i) ∈ (J j).inner := by
    by_contra no
    have b := hm.far i j le hj' _ hg _ hh eq no g hgi g he
    rw [D.self] at b
    omega
  exact ⟨.inr e,inside_sub hr hj' e⟩

def occupied (J : ℕ → Shape G) (M : ℕ → Set G) (n : ℕ) :=
  {x | ∃ i < n, ∃ g ∈ M i, x ∈ hole J g i}

def layer (J : ℕ → Shape G) (M : ℕ → Set G) (n i : ℕ) :=
  {B | ∃ g, Outer J M n i g ∧ B = hole J g i}

theorem by_outer (hr : Ready D J C l n) (hm : Marked D J M n) :
    occupied J M n = holes (⋃ i < n, layer J M n i) := by
  ext x
  constructor
  · rintro ⟨i,hi,g,hg,hx⟩
    obtain ⟨j,h,out,_,sub⟩ := outer_exists hr hm hi hg
    exact ⟨_,Set.mem_iUnion₂.mpr ⟨j,out.1,h,out,rfl⟩,sub hx⟩
  · rintro ⟨B,hB,hx⟩
    obtain ⟨i,hi,g,hg,rfl⟩ := Set.mem_iUnion₂.mp hB
    exact ⟨i,hi,g,hg.2.1,hx⟩

end Paper5.Reduction.Shapes
