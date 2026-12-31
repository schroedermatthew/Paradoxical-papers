import Paper5.ShapeNear

/-! # One insertion with deletion of conflicting outer holes (§14.3) -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset

variable {G Z : Type} [Group G] [TopologicalSpace Z] {S : Finset G} {k : ℕ} {H : ℤ}
  (D : Proper S) (J : ℕ → Shape G)

def put (P : Set (Mark G)) (i : ℕ) (v : G) :=
  insert (v,i) {p ∈ P | Apart D J (v,i) p}

def Changed (A B : Z → Set (Mark G)) (r : ℕ) :=
  ∀ z (p : Mark G), r < D.d 1 p.1 → (p ∈ B z ↔ p ∈ A z)

variable {D J} {F : ℕ → Space S k H} {n i : ℕ} {C l : ℝ}
  {P : Set (Mark G)} {v : G}

theorem put_scattered (hp : Scattered D J P n) (hi : i < n) (v : G) :
    Scattered D J (put D J P i v) n := by
  constructor
  · rintro p (rfl|⟨h,_⟩)
    · exact hi
    · exact hp.bounds p h
  · rintro p (rfl|⟨h,a⟩) q (rfl|⟨t,b⟩) ne
    · exact (ne rfl).elim
    · exact b
    · exact a.symm
    · exact hp.far _ h _ t ne

theorem put_keeps (hr : Ready D J C l n) (hh : History D J F n)
    (hp : Scattered D J P n) (hv : v ∈ fresh D J P i) {p : Mark G}
    (h : p ∈ P) (hi : i ≤ p.2) : p ∈ put D J P i v :=
  .inr ⟨h,fresh_apart hr hh hv h hi (hp.bounds _ h)⟩

theorem put_far (hr : Ready D J C l n) (hp : Scattered D J P n) (hi : i < n)
    {p : Mark G} (d : 3*span J n < D.d v p.1) :
    p ∈ put D J P i v ↔ p ∈ P := by
  constructor
  · rintro (rfl|⟨h,_⟩)
    · change 3*span J n < D.d v v at d
      rw [D.self] at d
      omega
    exact h
  · intro h
    exact .inr ⟨h,by_contra fun e => d.not_ge (conflict hr hi (hp.bounds _ h) e)⟩

structure Local (D : Proper S) (A B : Z → Set (Mark G)) (n : ℕ) (J : ℕ → Shape G) : Prop where
  spaced : ∀ z, Scattered D J (B z) n
  cl : ∀ p, IsClopen {z | p ∈ B z}
  change : ∃ r, Changed D A B r

def fill (D : Proper S) (J : ℕ → Shape G) (B : Z → Set (Mark G)) (i : ℕ) (v : G) :=
  fun z => if v ∈ fresh D J (B z) i then put D J (B z) i v else B z

variable {A B : Z → Set (Mark G)}

theorem Local.step (h : Local D A B n J) (hr : Ready D J C l n)
    (hi : i < n) (v : G) : Local D A (fill D J B i v) n J := by
  constructor
  · intro z
    unfold fill
    split
    · exact put_scattered (h.spaced _) hi v
    · exact h.spaced _
  · intro p
    let E := {z | v ∈ fresh D J (B z) i}
    have he : IsClopen E := fresh_clopen hr h.spaced h.cl i v
    have cp : IsClopen {z | p ∈ put D J (B z) i v} := by
      by_cases e : p = (v,i)
      · simp [e,put]; exact isClopen_univ
      by_cases a : Apart D J (v,i) p
      · simpa [put,e,a] using h.cl p
      · simp [put,e,a]; exact isClopen_empty
    have eq : {z | p ∈ fill D J B i v z} =
        E ∩ {z | p ∈ put D J (B z) i v} ∪ Eᶜ ∩ {z | p ∈ B z} := by
      ext z
      by_cases e : v ∈ fresh D J (B z) i <;> simp [fill,E,e]
    rw [eq]
    exact (he.inter cp).union (he.compl.inter (h.cl p))
  · obtain ⟨r,hc⟩ := h.change
    refine ⟨max r (D.d 1 v+3*span J n),fun z p d => ?_⟩
    have := D.triangle 1 v p.1
    rw [← hc z p (by omega)]
    unfold fill
    split
    · exact put_far hr (h.spaced z) hi (by omega)
    · rfl

theorem Local.keeps (h : Local D A B n J) (hr : Ready D J C l n)
    (hh : History D J F n) (i : ℕ) (v : G) (z : Z) (p : Mark G)
    (hp : p ∈ B z) (le : i ≤ p.2) : p ∈ fill D J B i v z := by
  unfold fill
  split
  · exact put_keeps hr hh (h.spaced z) (by assumption) hp le
  · exact hp

omit [TopologicalSpace Z] in
theorem Local.fills (i : ℕ) (v : G) (z : Z) :
    ∃ g ∈ descendants J (fill D J B i v z) i, D.d v g ≤ (J i).R := by
  unfold fill
  split
  · exact ⟨v,member_desc (.inl rfl),by rw [D.self]; omega⟩
  · exact not_not.mp (mt fresh_iff.mpr (by assumption))

def Keeps (B B' : Z → Set (Mark G)) (i : ℕ) :=
  ∀ z p, p ∈ B z → i ≤ p.2 → p ∈ B' z

omit [TopologicalSpace Z] in
theorem Keeps.preserves {B' : Z → Set (Mark G)} (e : Keeps B B' i)
    (hr : Ready D J C l n) (hb : ∀ z, Scattered D J (B z) n)
    (z : Z) {j : ℕ} (hi : i ≤ j) : descendants J (B z) j ⊆ descendants J (B' z) j := by
  rintro x ⟨p,hp,he⟩
  exact ⟨p,e z p hp (hi.trans (branch_sub hr ((hb z).bounds _ hp) he).1),he⟩

/-- §14.3 keeps the same radius bound for the entire scale. -/
theorem fill_finite {r : ℕ} (hr : Ready D J C l n) (hh : History D J F n)
    (hi : i < n) (h : Local D A B n J) (hc : Changed D A B r)
    {U : Set G} (hu : U.Finite)
    (ball : ∀ v ∈ U, D.d 1 v ≤ r + span J n + (J i).R) :
    ∃ B', Local D A B' n J ∧ Keeps B B' i ∧
      Changed D A B' (r + 4*span J n + (J i).R) ∧
      ∀ z, ∀ v ∈ U, ∃ g ∈ descendants J (B' z) i, D.d v g ≤ (J i).R := by
  induction U, hu using Set.Finite.induction_on with
  | empty => exact ⟨B,h,fun _ _ hp _ => hp,fun z p d => hc z p (by omega),by simp⟩
  | @insert a T _ _ ih =>
    obtain ⟨V,hv,e,far,c⟩ := ih (fun v h => ball v (.inr h))
    have e' : Keeps V (fill D J V i a) i := hv.keeps hr hh i a
    refine ⟨_,hv.step hr hi a,fun z p hp le => e' z p (e z p hp le) le,?_,?_⟩
    · intro z p hdist
      have := D.triangle 1 a p.1
      have ha := ball a (.inl rfl)
      rw [← far z p hdist]
      unfold fill
      split
      · exact put_far hr (hv.spaced z) hi (by omega)
      · rfl
    rintro z v (rfl|hv')
    · exact Local.fills _ _ _
    obtain ⟨g,hg,d⟩ := c z v hv'
    exact ⟨g,e'.preserves hr hv.spaced z le_rfl hg,d⟩

end Paper5.Reduction.Shapes
