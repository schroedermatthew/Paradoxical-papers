import Paper9.StabilizerAgreement

/-! §8.3. Extend an assignment of finite move sets, locally constant
on a stratum, to successively larger clopen parts of an open set.
Once a value is assigned it cannot change. No compactness needed. -/

open Filter Topology TopologicalSpace Finset
open scoped Classical
noncomputable section
namespace Paper9.Embed
variable {X G : Type} [TopologicalSpace X]

theorem clopen_basis (X : Type) [TopologicalSpace X] [ZeroDimensionalSpace X]
    [SecondCountableTopology X] :
    ∃ B : ℕ → Set X, (∀ n, IsClopen (B n)) ∧
      ∀ (x : X) (s : Set X), s ∈ 𝓝 x → ∃ n, x ∈ B n ∧ B n ⊆ s := by
  obtain ⟨U,hU,hc,hb⟩ := (isTopologicalBasis_isClopen (X := X)).exists_countable
  obtain ⟨B,hB⟩ := (hc.insert ∅).exists_eq_range (Set.insert_nonempty _ _)
  refine ⟨B,fun i => ?_,?_⟩
  · have h : B i ∈ insert ∅ U := hB.symm ▸ Set.mem_range_self i
    rcases h with h|h
    · rw [h]; exact isClopen_empty
    exact hU h
  intro x s hs
  obtain ⟨V,v,hx,sub⟩ := hb.mem_nhds_iff.mp hs
  obtain ⟨n,rfl⟩ : V ∈ Set.range B := hB ▸ (Set.mem_insert_of_mem _ v)
  exact ⟨n,hx,sub⟩

def fill (v : ℕ → X → Finset G) : ℕ → X → Finset G
  | 0,_ => ∅
  | n+1,x => if (fill v n x).Nonempty then fill v n x else v n x

theorem fill_lc {v : ℕ → X → Finset G} (h : ∀ i, LC (v i)) (n : ℕ) :
    LC (fill v n) := by
  induction n with
  | zero => intro x; exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    intro x
    filter_upwards [ih x,h n x] with y e f
    rw [fill,fill,e,f]

omit [TopologicalSpace X] in
theorem fill_stays {v : ℕ → X → Finset G} {n m : ℕ} {x : X}
    (h : (fill v n x).Nonempty) (le : n ≤ m) : fill v m x = fill v n x := by
  induction le with
  | refl => rfl
  | step _ ih => rw [fill,ih,ite_eq_left h]

omit [TopologicalSpace X] in
theorem fill_source {v : ℕ → X → Finset G} {n : ℕ} {x : X}
    (h : (fill v n x).Nonempty) : ∃ i, fill v n x = v i x := by
  induction n with
  | zero => exact (not_nonempty_empty h).elim
  | succ n ih =>
    rw [fill] at h ⊢
    split
    · exact ih (by assumption)
    · exact ⟨n,rfl⟩

structure Extension (Y : Set X) (T : X → Finset G) (J : Finset G) (O : Set X) where
  val : ℕ → X → Finset G
  lc : ∀ m, LC (val m)
  sub : ∀ m x, val m x ⊆ J
  stays : ∀ m x, (val m x).Nonempty → ∀ k ≥ m, val k x = val m x
  inside : ∀ m x, (val m x).Nonempty → x ∈ O
  correct : ∀ m x, (val m x).Nonempty → x ∈ Y → val m x = T x
  cover : ∀ x ∈ Y, ∀ᶠ m in atTop, (val m x).Nonempty

theorem extend [ZeroDimensionalSpace X] [SecondCountableTopology X]
    (Y : Set X) (T : X → Finset G) (J : Finset G) (O : Set X)
    (ho : IsOpen O) (hy : Y ⊆ O)
    (lc : ∀ x ∈ Y, ∀ᶠ y in 𝓝 x, y ∈ Y → T y = T x)
    (ne : ∀ x ∈ Y, (T x).Nonempty) (sub : ∀ x ∈ Y, T x ⊆ J) :
    Nonempty (Extension Y T J O) := by
  obtain ⟨B,hb,basis⟩ := clopen_basis X
  let Good := fun i : ℕ => ∃ x ∈ Y, B i ⊆ O ∧ ∀ y ∈ B i, y ∈ Y → T y = T x
  let w := fun i => if h : Good i then T h.choose else ∅
  let v := fun i x => if x ∈ B i then w i else ∅
  have vl (i : ℕ) : LC (v i) := by
    intro x
    filter_upwards [lc_mem (hb i) x] with y e
    simp only [v,e]
  have src (m : ℕ) (x : X) (h : (fill v m x).Nonempty) :
      ∃ y ∈ Y, fill v m x = T y ∧ x ∈ O ∧ (x ∈ Y → T x = T y) := by
    obtain ⟨i,e⟩ := fill_source h
    have a : x ∈ B i := by
      by_contra h'
      simp [e,v,h'] at h
    have b : Good i := by
      by_contra h'
      simp [e,v,w,h'] at h
    have s := b.choose_spec
    exact ⟨_,s.1,by rw [e]; simp only [v,w,ite_eq_left a,dite_eq_left b],
      s.2.1 a,s.2.2 x a⟩
  refine ⟨⟨fill v,fill_lc vl,?_,fun _ _ h _ hm => fill_stays h hm,?_,?_,?_⟩⟩
  · intro m x g hg
    obtain ⟨y,ey,h,_⟩ := src m x ⟨g,hg⟩
    exact sub y ey (h ▸ hg)
  · intro m x h
    obtain ⟨_,_,_,e,_⟩ := src _ _ h
    exact e
  · intro m x h hx
    obtain ⟨_,_,e,_,a⟩ := src _ _ h
    exact e.trans (a hx).symm
  intro x hx
  obtain ⟨i,hi,hs⟩ := basis x _ (show O ∩ {y | y ∈ Y → T y = T x} ∈ 𝓝 x from
    inter_mem (ho.mem_nhds (hy hx)) (lc x hx))
  have b : Good i := ⟨x,hx,fun _ h => (hs h).1,fun _ h => (hs h).2⟩
  have a : (fill v (i+1) x).Nonempty := by
    rw [fill]
    split
    · assumption
    simp only [v,w,ite_eq_left hi,dite_eq_left b]
    exact ne _ b.choose_spec.1
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  rwa [fill_stays a hn]

end Paper9.Embed
