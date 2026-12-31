import ExceptionalSets.Blocking

/-! # §2. A compact blocker minimal under deletion of any ball -/
open Set Filter
open scoped Classical
noncomputable section
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p}

theorem Blocks.mono {K L : Set ℤ_[p]} (b : Blocks T K) (sub : K ⊆ L) : Blocks T L := by
  intro s hs w δ ret x
  obtain ⟨y,h,e⟩ := b s hs w δ ret x
  exact ⟨y,sub h,e⟩

/-- Apply compactness to the union of cylinders traversed by each test path. -/
theorem blocks_inter (K : ℕ → Set ℤ_[p]) (cl : ∀ i, IsClosed (K i))
    (dec : ∀ i, K (i+1) ⊆ K i) (b : ∀ i, Blocks T (K i)) :
    Blocks T (⋂ i, K i) := by
  intro s hs w δ ret x
  have h := w.compact s x
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => K i ∩ w.trace s x) (fun i => fun _ e => ⟨dec i e.1,e.2⟩)
    (fun i => b i s hs w δ ret x) (h.inter_left (cl 0))
    (fun i => (cl i).inter h.isClosed)
  exact ⟨y,mem_iInter.mpr fun i => (mem_iInter.mp hy i).1,(mem_iInter.mp hy 0).2⟩

def Minimal (T : Pair p) (K : Set ℤ_[p]) :=
  Blocks T K ∧ ∀ s x, (K ∩ ball s x).Nonempty → ¬ Blocks T (K \ ball s x)

/-- Enumerate balls by natural centers, using density. -/
theorem enumerate_balls (p : ℕ) [hp : Fact p.Prime] :
    ∃ U : ℕ → Set ℤ_[p], (∀ i, IsOpen (U i)) ∧ ∀ s x, ∃ i, U i = ball s x := by
  obtain ⟨e,onto⟩ := exists_surjective_nat (ℕ × ℕ)
  refine ⟨fun i => ball (e i).1 (e i).2,fun _ => ball_open _ _,?_⟩
  intro s x
  have dense : Dense (Set.range (Nat.cast : ℕ → ℤ_[p])) := PadicInt.denseRange_natCast
  obtain ⟨a,ha,hn⟩ := dense.exists_mem_open
    (ball_open s x) ⟨x,rfl⟩
  obtain ⟨n,rfl⟩ := ha
  obtain ⟨i,hi⟩ := onto (s,n)
  refine ⟨i,?_⟩
  have h : PadicInt.toZModPow s (n : ℤ_[p]) = PadicInt.toZModPow s x := hn
  change ball (e i).1 ((e i).2 : ℤ_[p]) = _
  rw [hi]
  simp only [ball,h]

theorem minimal_blocker {Y : Set ℤ_[p]} (cl : IsClosed Y) (b : Blocks T Y) :
    ∃ K ⊆ Y, IsCompact K ∧ Minimal T K := by
  obtain ⟨U,op,onto⟩ := enumerate_balls p
  let step (i : ℕ) (D : Set ℤ_[p]) := if Blocks T (D \ U i) then D \ U i else D
  let D (i : ℕ) : Set ℤ_[p] := Nat.rec (motive := fun _ => Set ℤ_[p]) Y step i
  have eq (i) : D (i+1) = step i (D i) := rfl
  have dec (i) : D (i+1) ⊆ D i := by
    rw [eq]
    unfold step
    split
    · exact sdiff_subset
    · exact Subset.rfl
  have h (i) : IsClosed (D i) ∧ Blocks T (D i) := by
    induction i with
    | zero => exact ⟨cl,b⟩
    | succ i ih =>
      rw [eq]
      unfold step
      split
      · exact ⟨ih.1.sdiff (op i),‹_›⟩
      · exact ih
  have c (i) := (h i).1
  let K := ⋂ i, D i
  have sub (i) : K ⊆ D i := iInter_subset D i
  refine ⟨K,sub 0,(isClosed_iInter c).isCompact,blocks_inter D c dec (fun i => (h i).2),?_⟩
  intro s x ne ok
  obtain ⟨i,e⟩ := onto s x
  have now : Blocks T (D i \ U i) := ok.mono fun _ a => ⟨sub i a.1,e.symm ▸ a.2⟩
  obtain ⟨y,hy,inB⟩ := ne
  have bad := sub (i+1) hy
  rw [eq] at bad
  unfold step at bad
  rw [ite_eq_left now] at bad
  exact bad.2 (e.symm ▸ inB)

end ExceptionalSets
