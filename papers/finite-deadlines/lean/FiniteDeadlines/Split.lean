import FiniteDeadlines.Balls

/-! # §§2.1 and 4.3. Borel splitting into bounded short-step components -/

namespace FiniteDeadlines.Balls
variable {G X : Type*} [Group G] [MulAction G X]
variable {B : Balls G} {R : Setoid X} {r : X → ℕ} {x y z : X} {m n : ℕ}

/-- Paths inside one cell, with stays allowed. The radius is read at
the initial point of each step. -/
def path (B : Balls G) (R : Setoid X) (r : X → ℕ) : ℕ → X → X → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ z, path B R r n x z ∧ R z y ∧ B.close (r z) z y

theorem path_inside (p : B.path R r n x y) : R x y := by
  induction n generalizing y with
  | zero => exact (show x = y from p) ▸ R.refl _
  | succ n ih =>
    obtain ⟨z,q,h,_⟩ := p
    exact R.trans (ih q) h

theorem path_pad (p : B.path R r n x y) : B.path R r (n+1) x y :=
  ⟨y,p,R.refl _,1,B.one _,one_smul _ _⟩

theorem path_join (p : B.path R r n x y) (q : B.path R r m y z) :
    B.path R r (n+m) x z := by
  induction m generalizing z with
  | zero => exact (show y = z from q) ▸ p
  | succ m ih =>
    obtain ⟨w,h,e,c⟩ := q
    exact ⟨w,ih h,e,c⟩

theorem path_reverse (const : ∀ {x y}, R x y → r x = r y)
    (p : B.path R r n x y) : B.path R r n y x := by
  induction n generalizing y with
  | zero => exact (show x = y from p).symm
  | succ n ih =>
    obtain ⟨z,q,h,g,hg,rfl⟩ := p
    have back : B.path R r 1 (g • z) z :=
      ⟨_,rfl,R.symm h,g⁻¹,by rw [← const h]; exact B.inv hg,inv_smul_smul _ _⟩
    rw [Nat.add_comm]
    exact path_join back (ih q)

theorem path_diameter (const : ∀ {x y}, R x y → r x = r y)
    (p : B.path R r n x y) : B.close (r x * n) x y := by
  induction n generalizing y with
  | zero => exact ⟨1,B.one _,(one_smul G x).trans p⟩
  | succ n ih =>
    obtain ⟨z,q,h,g,hg,rfl⟩ := p
    obtain ⟨k,hk,hkz⟩ := ih q
    rw [← const (path_inside q)] at hg
    rw [Nat.mul_succ,Nat.add_comm]
    exact ⟨g*k,B.mul hg hk,by rw [mul_smul,hkz]⟩

/-- Every strict growth step adds a point to the finite cell. If a step
adds none, all longer paths already end in the reached set. -/
theorem path_shorten (fin : (cell R x).Finite) (p : B.path R r n x y) :
    B.path R r (cell R x).ncard x y := by
  let A := fun j => {z | B.path R r j x z}
  have sub (j) : A j ⊆ cell R x := fun _ h => path_inside h
  have inside (j) : (A j).Finite := fin.subset (sub j)
  have inc (j) : A j ⊆ A (j+1) := fun _ h => path_pad h
  have stable (j) (e : A (j+1) ⊆ A j) : ∀ i, A i ⊆ A j := by
    intro i
    induction i with
    | zero =>
      intro t ht
      have same : x = t := ht
      subst t
      suffices self : ∀ k, x ∈ A k from self j
      intro k
      induction k with
      | zero => exact rfl
      | succ k ih => exact inc k ih
    | succ i ih =>
      intro t ht
      obtain ⟨u,q,h,c⟩ := (show B.path R r (i+1) x t from ht)
      exact e (show B.path R r (j+1) x t from ⟨u,ih q,h,c⟩)
  have grow (j) (miss : y ∉ A j) : j < (A j).ncard := by
    induction j with
    | zero => exact (Set.ncard_pos (inside 0)).mpr ⟨x,rfl⟩
    | succ j ih =>
      have strict : A j ⊂ A (j+1) := ⟨inc j,fun h => miss (inc j (stable j h n p))⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (fun h => miss (inc j h)))
        (Set.ncard_lt_ncard strict (inside _)))
  exact not_not.mp fun miss => (grow _ miss).not_ge (Set.ncard_le_ncard (sub _) fin)

variable [MeasurableSpace X] [Countable G] [MeasurableConstSMul G X] [StandardBorelSpace X]

/-- Enumerate the last group move instead of projecting a Borel set along X. -/
theorem path_measurable (B : Balls G) (hr : Measurable r)
    (test : Measurable fun z : X × X => R z.1 z.2) (n : ℕ) :
    Measurable fun z : X × X => B.path R r n z.1 z.2 := by
  induction n with
  | zero => exact measurable_fst.eq measurable_snd
  | succ n ih =>
    have eq : (fun z : X × X => B.path R r (n+1) z.1 z.2) =
        fun z : X × X => ∃ g : G, B.path R r n z.1 (g⁻¹ • z.2) ∧
          R (g⁻¹ • z.2) z.2 ∧ g ∈ B.K (r (g⁻¹ • z.2)) := by
      funext z
      apply propext
      constructor
      · rintro ⟨u,q,h,g,hg,e⟩
        refine ⟨g,?_⟩
        rw [← e,inv_smul_smul]
        exact ⟨q,by rwa [e],hg⟩
      · rintro ⟨g,q,h,hg⟩
        exact ⟨_,q,h,g,hg,smul_inv_smul _ _⟩
    rw [eq]
    apply Measurable.exists
    intro g
    have mz : Measurable fun z : X × X => g⁻¹ • z.2 :=
      (measurable_const_smul _).comp measurable_snd
    have mk : Measurable fun i => g ∈ B.K i := measurable_of_countable _
    exact (ih.comp (measurable_fst.prodMk mz)).and
      ((test.comp (mz.prodMk measurable_snd)).and (mk.comp (hr.comp mz)))

/-- Split a finite Borel partition into components at a class-constant
radius. All close pairs survive and the diameter bound is local to the cell. -/
theorem split (B : Balls G) (R : Setoid X) (r : X → ℕ) (hr : Measurable r)
    (const : ∀ {x y}, R x y → r x = r y)
    (test : Measurable fun z : X × X => R z.1 z.2) (fin : ∀ x, (cell R x).Finite) :
    ∃ S : Setoid X, (Measurable fun z : X × X => S z.1 z.2) ∧
      (∀ ⦃x y⦄, S x y → R x y) ∧
      (∀ ⦃x y⦄, R x y → B.close (r x) x y → S x y) ∧
      (∀ ⦃x y⦄, S x y → B.close (r x * (cell R x).ncard) x y) := by
  let S : Setoid X := {
    r := fun x y => ∃ n, B.path R r n x y
    iseqv := by
      refine ⟨fun _ => ⟨0,rfl⟩,?_,?_⟩
      · rintro x y ⟨n,p⟩
        exact ⟨n,path_reverse const p⟩
      · rintro x y z ⟨n,p⟩ ⟨m,q⟩
        exact ⟨_,path_join p q⟩ }
  refine ⟨S,Measurable.exists (B.path_measurable hr test),?_,?_,?_⟩
  · rintro x y ⟨n,p⟩
    exact path_inside p
  · intro x y h c
    exact ⟨1,x,rfl,h,c⟩
  · rintro x y ⟨n,p⟩
    exact path_diameter const (path_shorten (fin x) p)

end FiniteDeadlines.Balls
