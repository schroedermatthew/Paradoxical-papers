import Paper7.SurplusOrbit

/-!
# Paper 7, Theorem B(a) for a suitable finite set of moves

Keep the labels of the finite packing and their inverses. Every word in these
labels transfers to the finite symmetric set even if several labels coincide.
The group need not be countable for this construction.
-/

noncomputable section
open Classical Filter

namespace Paper7.Pairing

variable {G X I J : Type} [Group G] [MulAction G X]

def relabel (e : I → J) (w : Word I) : Word J :=
  (w.1.map e, w.2.map e)

theorem eval_relabel (s : I → G) (S : Finset G) (e : I → S)
    (he : ∀ i, (e i).val = s i) (w : Word I) (x : X) :
    eval (moves Subtype.val) (relabel e w) x = eval (moves s) w x := by
  obtain ⟨(_|i),(_|j)⟩ := w <;> simp [relabel, eval, back, go, he, moves]

/-- A finite family of moves embeds as a list, possibly with repetitions,
in a finite symmetric set of group elements. -/
theorem symmetric_alphabet [Fintype I] (s : I → G) :
    ∃ S : Finset G, (∀ g ∈ S, g⁻¹ ∈ S) ∧ ∃ e : I → S, ∀ i, (e i).val = s i := by
  let S := Finset.univ.image s ∪ Finset.univ.image (fun i => (s i)⁻¹)
  have hm : ∀ i, s i ∈ S := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨S,?_,fun i => ⟨s i,hm i⟩,fun _ => rfl⟩
  intro g hg
  rcases Finset.mem_union.mp hg with h | h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    rw [inv_inv]
    exact hm i

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]

/-- Forget label repetitions while preserving both kinds of regularity. -/
theorem finite_support [Fintype I] (s : I → G) (w : X → Word I)
    (hw : BorelChoice w)
    (hi : Function.Involutive (fun x => eval (moves s) (w x) x))
    (hn : ∀ x, eval (moves s) (w x) x ≠ x)
    (hz : ZeroDimensionalSpace X → ∃ v : ℕ → X → Word I, (∀ n, IsLocallyConstant (v n)) ∧
      ∀ x, ∀ᶠ n in atTop, v n x = w x) :
    ∃ S : Finset G, (∀ g ∈ S, g⁻¹ ∈ S) ∧ ∃ w : X → Word S, SquareMatching S w := by
  obtain ⟨S,hs,e,he⟩ := symmetric_alphabet s
  have hb := hw.comp (relabel e)
  refine ⟨S,hs,_,squareMatching_of_words S _ hb (partner_measurable _ _ hb) ?_ ?_ ?_⟩
  · simpa only [Function.comp_apply, eval_relabel s S e he] using hi
  · intro x
    apply in_square
    simpa only [Function.comp_apply, eval_relabel s S e he] using hn x
  · intro h
    obtain ⟨v,hv,he'⟩ := hz h
    refine ⟨fun n => relabel e ∘ v n,fun n => (hv n).comp _,fun x => ?_⟩
    filter_upwards [he' x] with n hn
    exact congrArg (relabel e) hn

variable [CompactSpace X] [T2Space X] [Nonempty X]

/-- The countable-group assertion of Theorem B(a), proved for any group.
The finite symmetric set can depend on the action. -/
theorem theoremB_a_finite_moves (no : ¬ Flow.HasProbability G X) :
    ∃ S : Finset G, (∀ g ∈ S, g⁻¹ ∈ S) ∧ ∃ w : X → Word S, SquareMatching S w := by
  by_cases h : ZeroDimensionalSpace X
  · obtain ⟨n,l,hl,hi⟩ := Flow.surplus_clopen no
    let := hl.range_finite.fintype
    let e := (Fintype.equivFin (Set.range l)).symm
    let L := fromPacking l e hi
    obtain ⟨w,⟨v,hv,he⟩,hw,hn⟩ := L.match_baire_one
      (fun i => continuous_const_smul (labels l e i)⁻¹) (packet_local l e hl)
      (fun i => continuous_const_smul (labels l e i))
    have hb : BorelChoice w := borel_limit (fun m j => ((hv m).isClopen_fiber j).1.measurableSet) he
    exact finite_support (labels l e) w hb hw hn (fun _ => ⟨v,hv,he⟩)
  · obtain ⟨n,hp⟩ := Flow.surplus_packs no
    obtain ⟨k,s,w,hb,_,hw,hn⟩ := pairing_of_packs
      (fun g => (continuous_const_smul g).measurable) hp
    exact finite_support s w hb hw hn (fun h' => (h h').elim)

section Regularity

variable {S : Finset G} {w : X → Word S}

omit [ContinuousConstSMul G X] [CompactSpace X] [Nonempty X] in
/-- On the second-countable spaces of the paper, the ordered pairs of
matched vertices form a Borel subset of the product. -/
theorem SquareMatching.edges_borel [SecondCountableTopology X] (h : SquareMatching S w) :
    ∃ M : (square (orbitGraph (X := X) (fun i : S => i.val))).Subgraph,
      M.IsPerfectMatching ∧ MeasurableSet {p : X × X | M.Adj p.1 p.2} ∧
      ∀ x y, M.Adj x y ↔ eval (moves Subtype.val) (w x) x = y := by
  obtain ⟨_,hm,_,_,⟨M,hM,he⟩,_⟩ := h
  refine ⟨M,hM,?_,he⟩
  simp only [he]
  exact measurableSet_eq_fun (hm.comp measurable_fst) measurable_snd

omit [ContinuousConstSMul G X] [CompactSpace X] [Nonempty X] [T2Space X] [BorelSpace X] in
/-- In particular, for the discrete topology on the words the selected
function is a pointwise limit of continuous choices. -/
theorem SquareMatching.continuous_limit [ZeroDimensionalSpace X]
    [TopologicalSpace (Word S)] (h : SquareMatching S w) :
    ∃ v : ℕ → X → Word S, (∀ n, Continuous (v n)) ∧
      ∀ x, Tendsto (fun n => v n x) atTop (nhds (w x)) := by
  obtain ⟨_,_,_,_,_,hz⟩ := h
  obtain ⟨v,hv,he⟩ := hz inferInstance
  exact ⟨v,fun n => (hv n).continuous,fun x => tendsto_const_nhds.congr' ((he x).mono (fun _ h => h.symm))⟩

end Regularity

end Paper7.Pairing

