import Paper7.OrderCycle
import Paper7.OrderDivision
import Paper7.PairTheoremB
import Paper7.SurplusProbability

/-! # Paper 7, Theorem B(c). The six-step lists and ten-step cycles

We start with the action hypothesis, obtain a packing by §2.2, use §8.1 to
rank a forest in the original alphabet, and apply the finite partitions. We
also treat an arbitrary group by keeping a single finite symmetric alphabet
independent of the length. No assumption on point stabilizers is needed.
-/

noncomputable section
open Classical Function
namespace Paper7.Ordering
open Pairing

variable {X G J : Type} [Group G] [MulAction G X] {n k : ℕ}

/-- An edge with one of the given labels. Steps may be traversed in either
direction and use at most the indicated number of edges. -/
def Generator (s : J → G) (x y : X) : Prop := ∃ j, s j • x = y

def WordMove (s : J → G) (n : ℕ) (x y : X) : Prop :=
  ∃ w : List J, w.length ≤ n ∧ (w.map s).prod • x = y

theorem WordMove.compose {s : J → G} {m : ℕ} {x y z : X}
    (a : WordMove s m x y) (b : WordMove s n y z) (h : m+n ≤ k) : WordMove s k x z := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  exact ⟨v ++ u,by rw [List.length_append]; omega,by simp [mul_smul]⟩

/-- With a symmetric alphabet the bounds give words in that same alphabet,
including at points with nontrivial stabilizer. -/
theorem steps_word (s : J → G) (hs : ∀ i, ∃ j, s j = (s i)⁻¹)
    {x y : X} (h : Steps (Generator s) n x y) : WordMove s n x y := by
  suffices h' : WordMove s n x y ∧ WordMove s n y x from h'.1
  induction h with
  | stay x => exact ⟨⟨[],le_rfl,by simp⟩,⟨[],le_rfl,by simp⟩⟩
  | edge e =>
    obtain ⟨i,rfl⟩ := e
    obtain ⟨j,hj⟩ := hs i
    exact ⟨⟨[i],le_rfl,by simp⟩,⟨[j],le_rfl,by simp [hj]⟩⟩
  | rev _ ih => exact ih.symm
  | join _ _ h a b => exact ⟨a.1.compose b.1 h,b.2.compose a.2 (by omega)⟩

variable [MeasurableSpace X]

/-- The alphabet contains every step of the forest, with identity padding
eliminated in the graph distance. The rank is Borel as well. -/
theorem forest_of_packing [Fintype J] (s : J → G)
    (hgen : ∀ u : G, ∃ l : List J, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) (h : Packs G X (n+1) n) :
    ∃ F : Forest (Option J) X, BorelChoice F.rank ∧
      ∀ i x, Steps (Generator s) 1 x (F.g i x) := by
  obtain ⟨l,hf,hm,hi⟩ := h
  let _ := hf.fintype
  let e := (Fintype.equivFin (Set.range l)).symm
  let L := fromPacking l e hi
  obtain ⟨d,P,p,hp⟩ := paths_of_generators (X := X) (pad s) none rfl (pad_gen s hgen) (labels l e)
  have hb : ∀ i, Measurable (moves (labels l e) i (X := X)).symm :=
    fun i => hg (labels l e i)⁻¹
  have ha := L.arrow_borel hb (packet_borel l e hm)
  have hr := L.rank_borel hb (packet_borel l e hm)
  have ht : BorelChoice (P.data L.arrow L.rank) := by
    refine ha.prod (borel_table _ fun u => (ha.prod hr).pre ?_)
    unfold Pairing.Paths.source
    rw [hp]
    exact hg _
  let F : Forest (Option J) X :=
    ⟨moves (pad s),P.arrow L.arrow L.rank,P.height L.arrow L.rank,
      P.increases L.arrow L.rank L.strictly_increases,
      fun i => hg (pad s i),fun i => hg (pad s i)⁻¹,ht.comp P.next⟩
  refine ⟨F,ht.comp (fun t => Paths.score t (Paths.peak t)),?_⟩
  rintro (_ | i) x
  · change Steps _ _ _ ((1 : G) • x)
    rw [one_smul]
    exact (Steps.stay x).weaken (by decide)
  · exact Steps.edge ⟨i,rfl⟩

/-- Without specifying generators, symmetrize the alphabet of the original
packing. The same alphabet works simultaneously for every k. -/
theorem forest_finite_moves
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) (h : Packs G X (n+1) n) :
    ∃ (m : ℕ) (s : Fin m × Bool → G) (F : Forest (Fin m) X),
      (∀ i, ∃ j, s j = (s i)⁻¹) ∧ BorelChoice F.rank ∧
      ∀ i x, Steps (Generator s) 1 x (F.g i x) := by
  obtain ⟨l,hf,hm,hi⟩ := h
  let _ := hf.fintype
  let m := Fintype.card (Set.range l)
  let e := (Fintype.equivFin (Set.range l)).symm
  let L := fromPacking l e hi
  let s := fun i : Fin m × Bool => if i.2 then labels l e i.1 else (labels l e i.1)⁻¹
  have hb : ∀ i, Measurable (moves (labels l e) i (X := X)).symm :=
    fun i => hg (labels l e i)⁻¹
  let F : Forest (Fin m) X :=
    ⟨moves (labels l e),L.arrow,L.rank,L.strictly_increases,fun i => hg _,hb,
      L.arrow_borel hb (packet_borel l e hm)⟩
  refine ⟨m,s,F,?_,L.rank_borel hb (packet_borel l e hm),fun i _ => .edge ⟨(i,true),rfl⟩⟩
  intro i
  exact ⟨(i.1,!i.2),by cases i with | mk j b => cases b <;> simp [s]⟩

omit [Group G] [MulAction G X] in
/-- The lists and cycles in Theorem B(c), and the separate diameter
assertion in §8.4. A row is an ordered partition class with named positions. -/
def Divisions (R : X → X → Prop) : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (∃ L : Rows X k, Short R L) ∧
    (∃ σ : X ≃ᵐ X, (∀ x, minimalPeriod (⇑σ) x = k) ∧ ∀ x, Steps R 10 x (σ x)) ∧
    (∃ L : Rows X k, Diameter R (2*(k-1)) L)

omit [Group G] [MulAction G X] in
theorem Forest.divisions [Fintype J] (F : Forest J X) {R : X → X → Prop}
    (hg : ∀ i x, Steps R 1 x (F.g i x)) : Divisions R := by
  intro k hk
  obtain ⟨L,hL⟩ := F.lists hg hk
  exact ⟨⟨L,hL⟩,hL.cycles hk,F.division hg hk⟩

variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
  [BorelSpace X] [ContinuousConstSMul G X]

/-- The two finite-length conclusions of Theorem B(c) from absence of an
invariant probability. The fixed generators may be any finite alphabet
generating the group as a monoid, in particular any finite symmetric one. -/
theorem theoremB_c_lists [Fintype J] (s : J → G)
    (hgen : ∀ u : G, ∃ l : List J, (l.map s).prod = u)
    (no : ¬ Flow.HasProbability G X) : Divisions (Generator s (X := X)) := by
  obtain ⟨_,h⟩ := Flow.surplus_packs no
  obtain ⟨F,_,hf⟩ := forest_of_packing s hgen (fun u => (continuous_const_smul u).measurable) h
  exact F.divisions hf

/-- The finite-move variant of Theorem B(c) for the lists and cycles. -/
theorem theoremB_c_finite (no : ¬ Flow.HasProbability G X) :
    ∃ (m : ℕ) (s : Fin m × Bool → G),
      (∀ i, ∃ j, s j = (s i)⁻¹) ∧ Divisions (Generator s (X := X)) := by
  obtain ⟨_,h⟩ := Flow.surplus_packs no
  obtain ⟨m,s,F,hs,_,hf⟩ := forest_finite_moves (fun u => (continuous_const_smul u).measurable) h
  exact ⟨m,s,hs,F.divisions hf⟩

end Paper7.Ordering
