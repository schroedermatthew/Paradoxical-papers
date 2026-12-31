import Paper9.CutLift

/-! §§2.2–2.4 for any invariant Boolean algebra, including Borel sets.
No measurability or continuity of the coding inverse is needed. -/
open Set TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X Z : Type} [Group G] [MulAction G X]
    {C : Set X → Prop} {A B U R : Set X} {m n : ℕ}

lemma Factor.down {D : Type} [TopologicalSpace Z] [CompactSpace Z] [MulAction G Z]
    {d : X → D} (f : Factor G C d Z) {V W : Set Z}
    (a : ∀ x, f.e x ∈ V ↔ x ∈ A) (b : ∀ x, f.e x ∈ W ↔ x ∈ B)
    (p : Fits G V W m n) : Packs G C A B m n :=
  ⟨(f.pull_chart a b p.some).choose⟩

lemma Law.combine (h : Law G C) (hu : C U) (hr : R ⊆ B)
    (l : Packs G C (A \ U) (B \ R) 1 1) (t : Packs G C U R 1 1) : Packs G C A B 1 1 := by
  obtain ⟨p⟩ := l
  obtain ⟨q⟩ := t
  let z (i) (x : X) := if x ∈ U then q.step i x else p.step i x
  refine ⟨⟨z,?_,?_,?_⟩⟩
  · intro i
    refine ⟨((q.read i).1.union (p.read i).1).subset ?_,fun v => ?_⟩
    · rintro _ ⟨x,rfl⟩
      unfold z
      split
      · exact Or.inl (mem_range_self _)
      · exact Or.inr (mem_range_self _)
    have e : {x | z i x = v} =
        (U ∩ {x | q.step i x = v}) ∪ (Uᶜ ∩ {x | p.step i x = v}) := by
      ext x
      by_cases a : x ∈ U <;> simp [a,z]
    rw [e]
    exact h.union (h.inter hu ((q.read i).2 v)) (h.inter (h.compl hu) ((p.read i).2 v))
  · intro i x hx
    by_cases a : x ∈ U
    · simpa [z,a] using hr (q.into i x a)
    simpa [z,a] using (p.into i x ⟨hx,a⟩).1
  · intro i j x y hx hy e f
    by_cases a : x ∈ U <;> by_cases b : y ∈ U <;> simp only [z,a,b,ite_true,ite_false] at e f
    · exact q.inj i j x y a b e f
    · exact ((p.into j y ⟨hy,b⟩).2 (f ▸ q.into i x a)).elim
    · exact ((p.into i x ⟨hx,a⟩).2 (f.symm ▸ q.into j y b)).elim
    exact p.inj i j x y ⟨hx,a⟩ ⟨hy,b⟩ e f


variable [Countable G]

theorem Law.reserve (h : Law G C) (a : C A) (b : C B)
    (j : Packs G C A B (n+1) n) :
    ∃ R ⊆ B, C R ∧ Packs G C A (B \ R) (n+1) (n+1) ∧ Packs G C B R 1 (2*(n+1)-1) := by
  obtain ⟨p⟩ := j
  obtain ⟨Z,_,_,_,_,_,⟨f⟩⟩ := symbolic h (p.read_code h a b)
  obtain ⟨V,W,v,w,c,d,r,_⟩ := p.lift f
  obtain ⟨S,s,o,k,q⟩ := lemma1 v w (G := G) (n := n) ⟨r⟩
  exact ⟨f.e ⁻¹' S,fun x hx => (d x).mp (s hx),f.pull _ o,
    f.down c (fun x => and_congr (d x) Iff.rfl) k,f.down d (fun _ => Iff.rfl) q⟩

theorem Law.few (h : Law G C) (a : C A) (b : C B)
    (j : Packs G C A B m m) (q : ℕ) :
    ∃ U ⊆ A, C U ∧ Packs G C (A \ U) B 1 1 ∧ Packs G C U A ((q+1)*m) m := by
  obtain ⟨p⟩ := j
  obtain ⟨Z,_,_,_,_,_,⟨f⟩⟩ := symbolic h (p.read_code h a b)
  obtain ⟨V,W,v,w,c,d,r,_⟩ := p.lift f
  obtain ⟨S,s,o,k,t⟩ := lemma2 v w (G := G) (m := m) ⟨r⟩ q
  exact ⟨f.e ⁻¹' S,fun x hx => (c x).mp (s hx),f.pull _ o,
    f.down (fun x => and_congr (c x) Iff.rfl) d k,f.down (fun _ => Iff.rfl) c t⟩

def Test32 (G : Type) [Group G] [MulAction G X] (C : Set X → Prop) :=
  ∀ A B : Set X, C A → C B → ∀ a b : ℕ,
    Packs G C A B (3*a) (2*b) → Packs G C A B a b

def AlmostUnperforated (G : Type) [Group G] [MulAction G X] (C : Set X → Prop) :=
  ∀ A B : Set X, C A → C B → ∀ n : ℕ, 0 < n →
    Packs G C A B (n+1) n → Packs G C A B 1 1

theorem Law.proposition3 (h : Law G C) (ht : Test32 G C) : AlmostUnperforated G C := by
  intro A B a b n _ j
  obtain ⟨p⟩ := j
  obtain ⟨Z,_,_,_,_,_,⟨f⟩⟩ := symbolic h (p.read_code h a b)
  obtain ⟨V,W,v,w,c,d,r,_⟩ := p.lift f
  let k := n * Width n
  obtain ⟨S,s,o,T,_,u,l,t⟩ := parameters v w (G := G) (n := n) ⟨r⟩ k (3^k)
    (Nat.lt_two_pow_self (n := k)).le
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have win (i : ℕ) (z : Packs G C (f.e ⁻¹' T) (f.e ⁻¹' S) (3^i) (2^i)) :
      Packs G C (f.e ⁻¹' T) (f.e ⁻¹' S) 1 1 := by
    induction i with
    | zero => exact z
    | succ i ih =>
      rw [pow_succ',pow_succ'] at z
      exact ih (ht _ _ (f.pull _ u) (f.pull _ o) _ _ z)
  exact h.combine (f.pull _ u) (fun x hx => (d x).mp (s hx))
    (f.down (fun x => and_congr (c x) Iff.rfl) (fun x => and_congr (d x) Iff.rfl) l)
    (win k (f.down (fun _ => Iff.rfl) (fun _ => Iff.rfl) t))

end Paper9.Cut
