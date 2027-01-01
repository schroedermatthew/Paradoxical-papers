import SolvableProof.Batch

/-! # Joining families along a slowly changing number

Lemma 24. -/

noncomputable section
namespace PolycyclicQuotients
open scoped Classical
open SolvableHyperfinite (Ambient Cell Batch BM BR)

/-- **Lemma 24.** The families `F i` are given on the sets `h ≤ u i` for an increasing sequence of
bounds. A pair in `T` changes `h` by at most one step of the sequence. The union over the bands of
`h` needs twice as many families. All points of a cell have the same band `i`. -/
theorem bands {X : Type} [MeasurableSpace X] {A : Ambient X} {T : X → X → Prop}
    (sym : ∀ x y, T x y → T y x) {h : X → ℕ} (hb : Measurable h) {u : ℕ → ℕ} (mono : StrictMono u)
    (step : ∀ i x y, T x y → h x ≤ u i → h y ≤ u (i+1)) {k : ℕ} (F : ℕ → Batch A k)
    (_sub : ∀ i x, (F i).dom x → h x ≤ u i) (cov : ∀ i x, h x ≤ u i → (F i).dom x)
    (sep : ∀ i, (F i).Apart T) :
    ∃ G : Batch A (2*k), (∀ x, G.dom x) ∧ G.Apart T ∧ ∀ j x, ∃ i j', ∀ y, G.atI j x y →
      (F i).atI j' x y ∧ IsLeast {i | h x ≤ u i} i ∧ IsLeast {i | h y ≤ u i} i := by
  have unb (n : ℕ) : ∃ i, n ≤ u i := ⟨n,mono.le_apply⟩
  let band (x : X) := Nat.find (unb (h x))
  have is (x : X) : IsLeast {i | h x ≤ u i} (band x) :=
    ⟨Nat.find_spec (unb (h x)),fun _ l => Nat.find_min' _ l⟩
  have bandb (i : ℕ) : BM fun x => band x = i := by
    have lev (m : ℕ) : BM fun x => h x ≤ m := hb (measurableSet_Iic (a := m))
    refine BM.of_iff (p := fun x => h x ≤ u i ∧ ∀ j, j < i → ¬ h x ≤ u j)
      ((lev _).conj (BM.all fun j => (BM.const _).imp (lev _).neg)) fun x => ⟨fun ⟨l,k⟩ => ?_,?_⟩
    · rcases ((is x).2 l).lt_or_eq with q|q
      · exact (k _ q (is x).1).elim
      · exact q
    · rintro rfl
      exact ⟨(is x).1,fun j hj l => absurd ((is x).2 l) (by omega)⟩
  let one (e : Fin 2) (j : Fin k) : Cell A := {
    rel := fun x y => band x % 2 = e ∧ band x = band y ∧ (F (band x)).atI j x y
    br := by
      refine BM.of_iff (p := fun z : X × X => ∃ i, (band z.1 = i ∧ band z.2 = i) ∧
          i % 2 = e ∧ (F i).atI j z.1 z.2) (BM.ex fun i => (((bandb i).pull measurable_fst).conj
          ((bandb i).pull measurable_snd)).conj ((BM.const _).conj ((F i).atI j).br)) fun z => ⟨?_,
          fun ⟨a,b,c⟩ => ⟨_,⟨rfl,b.symm⟩,a,c⟩⟩
      rintro ⟨i,⟨rfl,b⟩,a,c⟩
      exact ⟨a,b.symm,c⟩
    ambient := fun _ _ ⟨_,_,c⟩ => ((F _).atI j).ambient c
    rev := by
      rintro x y ⟨a,b,c⟩
      exact ⟨b ▸ a,b.symm,b ▸ ((F _).atI j).rev c⟩
    join := by
      rintro x y z ⟨a,b,c⟩ ⟨_,b',c'⟩
      exact ⟨a,b.trans b',((F _).atI j).join c (by rw [b]; exact c')⟩ }
  let ι := finProdFinEquiv (m := 2) (n := k)
  refine ⟨⟨fun a => one (ι.symm a).1 (ι.symm a).2⟩,fun x => ?_,fun a x y dx dy t => ?_,
    fun a x => ⟨band x,(ι.symm a).2,fun y ⟨_,b,c⟩ => ⟨c,is x,b ▸ is y⟩⟩⟩
  · obtain ⟨j,hj⟩ := cov _ x (is x).1
    refine ⟨ι (⟨band x % 2,Nat.mod_lt _ (by decide)⟩,j),?_⟩
    change (one (ι.symm (ι _)).1 (ι.symm (ι _)).2).rel x x
    rw [Equiv.symm_apply_apply]
    exact ⟨rfl,rfl,hj⟩
  · have a := (is y).2 (step _ x y t (is x).1)
    have b := (is x).2 (step _ y x (sym x y t) (is y).1)
    have q : band x = band y := by
      have := dx.1.trans dy.1.symm
      omega
    exact ⟨dx.1,q,sep _ _ dx.2.2 (q ▸ dy.2.2) t⟩

end PolycyclicQuotients
