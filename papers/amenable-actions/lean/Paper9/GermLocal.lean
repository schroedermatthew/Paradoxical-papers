import Paper9.GermTransport

/-! Choose one representative for each link class over a single
point. Closedness rules out links between distinct classes after shrinking. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}

variable {v : Set X} {I J : Type}

def Coord (A : Atlas E s) (p : J → X) := ∃ (r : J → J) (c : J → H X),
  (∀ j, A.has (c j) (p (r j))) ∧ (∀ j, c j (p (r j)) = p j) ∧
    ∀ j k, A.rel (p j) (p k) → r j = r k

theorem coord (A : Atlas E s) (p : J → X) (hp : ∀ j, p j ∈ s) : Coord A p := by
  let R : Setoid J := ⟨fun j k => A.rel (p j) (p k),
    ⟨fun j => A.self (hp j),fun h => A.symm h,fun h k => A.trans h k⟩⟩
  let r (j : J) := (Quotient.mk R j).out
  have hr (j : J) : A.rel (p (r j)) (p j) :=
    Quotient.exact (s := R) (Quotient.out_eq (Quotient.mk R j))
  unfold Atlas.rel Link at hr
  choose c hc ec using hr
  exact ⟨r,c,hc,ec,fun j k h => congrArg Quotient.out (Quotient.sound (s := R) h)⟩

theorem small_links [Finite I] [Finite J] [ZeroDimensionalSpace X] (A : I → Atlas E s)
    (x : X) {O : Set X} (ho : IsOpen O) (xo : x ∈ O) (t : J → H X)
    (into : ∀ j, t j x ∈ s) :
    ∃ (r : I → J → J) (c : I → J → H X) (B : Set X), IsClopen B ∧ x ∈ B ∧ B ⊆ O ∧
    (∀ i j z, z ∈ B → (A i).has (c i j) (t (r i j) z)) ∧
    (∀ i j z, z ∈ B → c i j (t (r i j) z) ∈ t j '' O) ∧
    ∀ i j k z w, z ∈ B → w ∈ B →
      (A i).rel (t j z) (t k w) → r i j = r i k := by
  have C := fun i => coord (A i) (fun j => t j x) into
  unfold Coord at C
  choose r c hc he hr using C
  have loc : ∀ᶠ z in 𝓝 x, ∀ i j, (A i).has (c i j) (t (r i j) z) ∧
      c i j (t (r i j) z) ∈ t j '' O := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => Eventually.and
      ((t (r i j)).continuous.continuousAt.eventually ((A i).stable (hc i j))) ?_
    apply ((c i j).continuous.comp (t (r i j)).continuous).continuousAt.eventually
    apply ((t j).isOpenMap O ho).mem_nhds
    exact ⟨x,xo,(he i j).symm⟩
  have sep : ∀ᶠ p in 𝓝 (x,x), ∀ i j k,
      (A i).rel (t j p.1) (t k p.2) → r i j = r i k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases h : r i j = r i k
    · exact Eventually.of_forall fun _ _ => h
    have hn : (t j x,t k x) ∈ {p : X × X | (A i).rel p.1 p.2}ᶜ := fun g => h (hr i j k g)
    have ct := (((t j).continuous.comp continuous_fst).prodMk
      ((t k).continuous.comp continuous_snd) : Continuous (fun z : X × X => (t j z.1,t k z.2)))
    filter_upwards [ct.continuousAt (x := (x,x)) ((A i).closed.isOpen_compl.mem_nhds hn)]
      with z hz using fun g => (hz g).elim
  rw [nhds_prod_eq] at sep
  obtain ⟨U,hU,V,hV,sub⟩ := mem_prod_iff.mp sep
  obtain ⟨B,hB,xb,b⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds xo) (inter_mem loc (inter_mem hU hV)))
  exact ⟨r,c,B,hB,xb,fun _ h => (b h).1,fun i j _ h => ((b h).2.1 i j).1,
    fun i j _ h => ((b h).2.1 i j).2,fun i j k z w hz hw =>
      sub (show (z,w) ∈ U ×ˢ V from ⟨(b hz).2.2.1,(b hw).2.2.2⟩) i j k⟩

end Paper9.Germ
