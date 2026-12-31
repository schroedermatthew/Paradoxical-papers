import Paper7.TypeDisplay
import Paper7.OrderSites

/-! # Paper 7, §3.6. Finite equidecompositions and Borel types

Recover the piece labels by finite Borel choice, including when the
input space is empty. A Borel rearrangement with an extra summand
restricts to a packing of its first summand.
-/

open Function Set Classical
namespace Paper7.Types
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
    {i j : ℕ}

theorem packs_of_moves (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (f : X × Fin i → X × Fin j) (mf : Measurable f) (hf : Injective f)
    (s : Finset G) (step : ∀ p, ∃ g ∈ s, g • p.1 = (f p).1) :
    Packs G X i j := by
  let t := insert (1 : G) s
  let : Nonempty ↥t := ⟨1,Finset.mem_insert_self _ _⟩
  let P := fun (p : X × Fin i) (g : ↥t) => g.val • p.1 = (f p).1
  have hm (g : ↥t) : MeasurableSet {p | P p g} :=
    measurableSet_eq_fun ((hg g.val).comp measurable_fst) mf.fst
  have hp (p) : ∃ g, P p g := by
    obtain ⟨g,hg',e⟩ := step p
    exact ⟨⟨g,Finset.mem_insert_of_mem hg'⟩,e⟩
  obtain ⟨a,ma,ha⟩ := Ordering.finite_choice P hm hp
  let l : Code G X i j := fun p => ((a p).val,(f p).2)
  have ml : Pairing.BorelChoice l :=
    (ma.comp Subtype.val).prod (g := fun p => (f p).2)
      (fun z => mf.snd (measurableSet_singleton z))
  have fin : (range l).Finite :=
    (t.finite_toSet.prod (finite_univ (α := Fin j))).subset (by
      rintro _ ⟨p,rfl⟩
      exact ⟨(a p).property,mem_univ _⟩)
  have eq : dispatch l = f := funext fun p => Prod.ext (ha p) rfl
  exact ⟨l,fin,ml,eq.symm ▸ hf⟩

theorem related_of_equiv (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (h : BorelEquiv G X i j) : Related G (copies X i) (copies X j) := by
  obtain ⟨l,lf,lm,hb⟩ := h
  have md := measurable_dispatch hg lf lm
  let e := Equiv.ofBijective (dispatch l) hb
  have ms : Measurable e.symm := by
    intro s hs
    rw [← e.image_eq_preimage_symm]
    exact (md.measurableEmbedding hb.1).measurableSet_image' hs
  let u : (X × Fin i) ≃ᵐ (X × Fin j) := ⟨e,md,ms⟩
  let r := lf.image Prod.fst
  exact ⟨u,r.toFinset,fun p =>
    ⟨(l p).1,r.mem_toFinset.mpr ⟨_,mem_range_self p,rfl⟩,rfl⟩⟩

theorem restrict (hg : ∀ g : G, Measurable (fun x : X => g • x)) (A : Display X)
    (h : Related G (join (copies X i) A) (copies X j)) : Packs G X i j := by
  obtain ⟨e,s,move⟩ := h
  let f : X × Fin i → X × Fin j := fun p => e (Sum.inl p)
  have mf : Measurable f := e.measurable.comp measurable_inl
  have hf : Injective f := fun _ _ he => Sum.inl.inj (e.injective he)
  exact packs_of_moves hg f mf hf s (fun p => move (Sum.inl p))

end Paper7.Types
