import Paper5.ShapeRegion

/-! # Finite windows for the mark tests in §§13 and 14 -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset Filter Topology

variable {G : Type} [Group G] {S : Finset G} {k : ℕ} {H : ℤ}
  (D : Proper S) (J : ℕ → Shape G) (P : Set (Mark G))

def span (n : ℕ) := (range n).sup fun i => (J i).L + (J i).R + (J i).diam

def fresh (j : ℕ) : Set G := {v | ∀ g ∈ descendants J P j, (J j).R < D.d v g}

variable {D J P} {Q : Set (Mark G)} {i n : ℕ} {C l : ℝ}

omit [Group G] in
theorem span_le (J : ℕ → Shape G) (hi : i < n) :
    (J i).L + (J i).R + (J i).diam ≤ span J n :=
  le_sup (f := fun t => (J t).L + (J t).R + (J t).diam) (mem_range.mpr hi)

theorem near_hole (hr : Ready D J C l n) {x g : G}
    (hi : i < n) (hx : x ∈ hole J g i) : D.d g x ≤ span J n := by
  have := span_le J hi
  have := hr.radius_hole hi hx
  omega

theorem near_desc (hr : Ready D J C l n) {x : G} {p : Mark G}
    (hp : p.2 < n) (hx : (x,i) ∈ branch J p.2 p.1) : D.d p.1 x ≤ span J n := by
  obtain ⟨le,sub⟩ := branch_sub hr hp hx
  exact near_hole hr hp (sub (center_mem hr i (le.trans_lt hp) _))

theorem conflict (hr : Ready D J C l n) {p q : Mark G}
    (hp : p.2 < n) (hq : q.2 < n) (e : ¬ Apart D J p q) :
    D.d p.1 q.1 ≤ 3*span J n := by
  unfold Apart at e
  push Not at e
  obtain ⟨x,hx,y,hy,h⟩ := e
  have := span_le J ((min_le_left p.2 q.2).trans_lt hp)
  have := near_hole hr hp hx
  have := near_hole hr hq hy
  have := D.triangle p.1 x y
  have he := D.triangle p.1 y q.1
  rw [D.symm y q.1] at he
  omega

theorem fresh_iff {x : G} :
    x ∈ fresh D J P i ↔ ¬ ∃ g ∈ descendants J P i, D.d x g ≤ (J i).R := by
  simp [fresh]

theorem fresh_apart {F : ℕ → Space S k H} (hr : Ready D J C l n)
    (hh : History D J F n) {v : G} (hv : v ∈ fresh D J P i)
    {p : Mark G} (hp : p ∈ P) (hi : i ≤ p.2) (h : p.2 < n) :
    Apart D J (v,i) p := by
  change ∀ x ∈ hole J v i, ∀ y ∈ hole J p.1 p.2, (J (min i p.2)).L < D.d x y
  rw [min_eq_left hi]
  exact spacing hr (hh.covers _ h) hi h (fun g hg => hv g ⟨p,hp,hg⟩)

variable {Z : Type} [TopologicalSpace Z] {A : Z → Set (Mark G)}

theorem test_clopen {p : Z → Prop} (h : ∀ z, ∀ᶠ t in 𝓝 z, p t ↔ p z) :
    IsClopen {z | p z} := by
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr (fun z hz => ?_)),
    isOpen_iff_mem_nhds.mpr (fun z hz => ?_)⟩
  · exact (h z).mono fun _ e b => hz (e.mp b)
  · exact (h z).mono fun _ e => e.mpr hz

theorem near_eq (D : Proper S) (ca : ∀ p, IsClopen {z | p ∈ A z})
    (z : Z) (v : G) (r n : ℕ) :
    ∀ᶠ t in 𝓝 z, ∀ p : Mark G, p.2 < n → D.d p.1 v ≤ r → (p ∈ A t ↔ p ∈ A z) := by
  have h (p) : ∀ᶠ t in 𝓝 z, p ∈ A t ↔ p ∈ A z := by
    by_cases e : p ∈ A z
    · filter_upwards [(ca p).isOpen.mem_nhds e] with t ht using iff_of_true ht e
    · filter_upwards [(ca p).isClosed.isOpen_compl.mem_nhds e] with t ht using iff_of_false ht e
  filter_upwards [(eventually_all_finite ((D.finite v r).prod (range n).finite_toSet)).mpr
    (fun p _ => h p)] with t ht
  exact fun p hi hv => ht p ⟨by rwa [Set.mem_ofPred_eq,D.symm],mem_range.mpr hi⟩

theorem region_clopen (hr : Ready D J C l n) (ha : ∀ z, Scattered D J (A z) n)
    (ca : ∀ p, IsClopen {z | p ∈ A z}) (v : G) : IsClopen {z | v ∈ region J (A z)} := by
  apply test_clopen
  intro z
  filter_upwards [near_eq D ca z v (span J n) n] with t ht
  constructor
  · rintro ⟨p,hp,hx⟩
    have h := (ha t).bounds p hp
    exact ⟨p,(ht p h (near_hole hr h hx)).mp hp,hx⟩
  · rintro ⟨p,hp,hx⟩
    have h := (ha z).bounds p hp
    exact ⟨p,(ht p h (near_hole hr h hx)).mpr hp,hx⟩

theorem fresh_clopen (hr : Ready D J C l n) (ha : ∀ z, Scattered D J (A z) n)
    (ca : ∀ p, IsClopen {z | p ∈ A z}) (i : ℕ) (v : G) :
    IsClopen {z | v ∈ fresh D J (A z) i} := by
  apply test_clopen
  intro z
  filter_upwards [near_eq D ca z v (span J n + (J i).R) n] with t ht
  rw [fresh_iff,fresh_iff]
  apply not_congr
  have le {p : Mark G} {g : G} (h : p.2 < n)
      (e : (g,i) ∈ branch J p.2 p.1) (d : D.d v g ≤ (J i).R) :
      D.d p.1 v ≤ span J n + (J i).R :=
    (D.triangle _ g _).trans (Nat.add_le_add (near_desc hr h e) (by rwa [D.symm]))
  constructor
  · rintro ⟨g,⟨p,hp,hx⟩,d⟩
    have h := (ha t).bounds p hp
    exact ⟨g,⟨p,(ht p h (le h hx d)).mp hp,hx⟩,d⟩
  · rintro ⟨g,⟨p,hp,hx⟩,d⟩
    have h := (ha z).bounds p hp
    exact ⟨g,⟨p,(ht p h (le h hx d)).mpr hp,hx⟩,d⟩

end Paper5.Reduction.Shapes
