import Paper1.Choices
import Paper1.Presentations
import Mathlib.Combinatorics.Hall.Finite

/-!
# Paper 1: ordinary matchings along labels (Section 9.2)

The theorems of Hall and Tutte give a matching without any topology. One label and one direction are
chosen for each matched edge. The initial vertices with a given label form the pieces.
-/

namespace Paper1

/-! ### The ordinary theorems -/

section Graphs

variable {V : Type*} {G : SimpleGraph V} {A W : Set V}

/-- **Hall's condition** for the finite subsets of `A`. -/
def Hall (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ E : Finset V, (∀ x ∈ E, x ∈ A) → E.card ≤ {y | ∃ x ∈ E, G.Adj x y}.ncard

/-- An injective choice of neighbors outside `A` is a matching that covers `A`. -/
theorem exists_matching_of_injective {f : A → V} (hf : Function.Injective f)
    (hadj : ∀ a : A, G.Adj (a : V) (f a)) (hfA : ∀ a, f a ∉ A) :
    ∃ m, IsMatchingOn G (A ∪ Set.range f) m := by
  classical
  let m : V → V := fun v => if hv : v ∈ A then f ⟨v, hv⟩ else
    if h : ∃ a, f a = v then (h.choose : V) else v
  have h1 : ∀ a : A, m a = f a := fun a => dif_pos a.2
  have h2 : ∀ a : A, m (f a) = a := by
    intro a
    have h3 : ∃ a', f a' = f a := ⟨a, rfl⟩
    have h4 : m (f a) = h3.choose := (dif_neg (hfA a)).trans (dif_pos h3)
    rw [h4, hf h3.choose_spec]
  refine ⟨m, ⟨?_, ?_, ?_⟩⟩
  · rintro x (hx | ⟨a, rfl⟩)
    · exact Or.inr ⟨⟨x, hx⟩, (h1 ⟨x, hx⟩).symm⟩
    · rw [h2]
      exact Or.inl a.2
  · rintro x (hx | ⟨a, rfl⟩)
    · rw [h1 ⟨x, hx⟩]
      exact hadj ⟨x, hx⟩
    · rw [h2]
      exact (hadj a).symm
  · rintro x (hx | ⟨a, rfl⟩)
    · rw [h1 ⟨x, hx⟩, h2]
    · rw [h2, h1]

/-- **Hall's theorem, as an injective choice of neighbors** (Section 1.4). For finitely many sources
this is the finite marriage theorem. The general case follows by compactness. -/
theorem exists_injective_of_hall (hlf : ∀ a ∈ A, {b | G.Adj a b}.Finite) (h : Hall G A) :
    ∃ f : A → V, Function.Injective f ∧ ∀ a : A, G.Adj (a : V) (f a) := by
  classical
  let N : A → Finset V := fun a => (hlf a a.2).toFinset
  have hN : ∀ a b, b ∈ N a ↔ G.Adj a b := fun a b => Set.Finite.mem_toFinset _
  -- the finite marriage theorem for the sources in a finite set `J`
  have hfin : ∀ J : Finset A, ∃ f : J → V, Function.Injective f ∧ ∀ a : J, f a ∈ N a := by
    intro J
    refine (Finset.all_card_le_biUnion_card_iff_existsInjective' fun a : J => N a).1 fun s => ?_
    have h1 := h (s.image fun a : J => ((a : A) : V)) fun x hx => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
      exact a.1.2
    rw [Finset.card_image_of_injective _ fun a a' e => Subtype.ext (Subtype.ext e)] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp [hN]
  haveI : ∀ a, Nonempty (N a) := fun a => by
    obtain ⟨f, _, hf⟩ := hfin {a}
    exact ⟨⟨_, hf ⟨a, Finset.mem_singleton_self a⟩⟩⟩
  obtain ⟨f, hf⟩ := exists_choice_of_finite (β := fun a : A => N a)
    (fun a a' b b' => a ≠ a' → (b : V) ≠ b') fun J => by
      obtain ⟨f, hf, hfN⟩ := hfin J
      refine ⟨fun a => if ha : a ∈ J then ⟨f ⟨a, ha⟩, hfN _⟩ else Classical.arbitrary _,
        fun a ha a' ha' hne => ?_⟩
      simp only [dif_pos ha, dif_pos ha']
      exact fun e => hne (congrArg Subtype.val (hf e))
  exact ⟨fun a => f a, fun a a' e => by_contra fun hne => hf a a' hne e, fun a => (hN a _).1 (f a).2⟩

/-- **Hall's theorem for one side.** If Hall's condition holds on the side `A`, some matching covers
`A`. -/
theorem exists_matching_of_hall (hlf : ∀ a ∈ A, {b | G.Adj a b}.Finite)
    (hbip : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (h : Hall G A) :
    ∃ W m, A ⊆ W ∧ IsMatchingOn G W m := by
  obtain ⟨f, hf, hadj⟩ := exists_injective_of_hall hlf h
  obtain ⟨m, hm⟩ := exists_matching_of_injective hf hadj fun a => (hbip _ _ (hadj a)).1 a.2
  exact ⟨_, m, Set.subset_union_left, hm⟩

/-- **Hall's theorem for both sides** `A` and `W \ A` (Section 1.4). Let `f` and `g` be the injective
choices for the two sides, let `A₀` be the part of `A` that `g` misses, and `A_{n+1} = g (f (A_n))`. The
matching uses `f` on the union of the `A_n` and the inverse of `g` on the rest of `A`. -/
theorem exists_matching_of_hall_both (hlf : ∀ a ∈ W, {b | G.Adj a b}.Finite)
    (hW : ∀ x y, G.Adj x y → y ∈ W) (hAW : A ⊆ W) (hbip : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (hA : Hall G A) (hB : Hall G (W \ A)) : ∃ m, IsMatchingOn G W m := by
  classical
  obtain ⟨f, hf, hfadj⟩ := exists_injective_of_hall (fun a ha => hlf a (hAW ha)) hA
  obtain ⟨g, hg, hgadj⟩ := exists_injective_of_hall (A := W \ A) (fun a ha => hlf a ha.1) hB
  have hf' : ∀ a : A, f a ∈ W \ A := fun a => ⟨hW _ _ (hfadj a), (hbip _ _ (hfadj a)).1 a.2⟩
  have hg' : ∀ b : (W \ A : Set V), g b ∈ A := fun b => by
    by_contra h
    exact b.2.2 ((hbip _ _ (hgadj b)).2 h)
  let gf : A → A := fun a => ⟨g ⟨f a, hf' a⟩, hg' _⟩
  let D : Set A := ⋃ n : ℕ, gf^[n] '' {a | ∀ b, g b ≠ a}
  have hstep : ∀ a ∈ D, gf a ∈ D := fun a ha => by
    obtain ⟨n, a₀, ha₀, rfl⟩ := Set.mem_iUnion.1 ha
    exact Set.mem_iUnion.2 ⟨n + 1, a₀, ha₀, Function.iterate_succ_apply' gf n a₀⟩
  -- outside `D` the inverse of `g` is defined
  have hout : ∀ a : A, a ∉ D → ∃ b, g b = a := fun a ha => by
    by_contra h
    push Not at h
    exact ha (Set.mem_iUnion.2 ⟨0, a, h, rfl⟩)
  -- `g b` lies in `D` exactly when `b` lies in `f(D)`
  have hiff : ∀ b : (W \ A : Set V), (⟨g b, hg' b⟩ : A) ∈ D → ∃ a ∈ D, f a = b := fun b hb => by
    obtain ⟨n, a₀, ha₀, e⟩ := Set.mem_iUnion.1 hb
    rcases n with _ | n
    · exact absurd (congrArg Subtype.val e).symm (ha₀ b)
    · rw [Function.iterate_succ_apply'] at e
      refine ⟨gf^[n] a₀, Set.mem_iUnion.2 ⟨n, a₀, ha₀, rfl⟩, ?_⟩
      exact congrArg Subtype.val (hg (congrArg Subtype.val e))
  let h : A → V := fun a => if ha : a ∈ D then f a else (hout a ha).choose
  have h1 : ∀ a ∈ D, h a = f a := fun a ha => dif_pos ha
  have h2 : ∀ a ∉ D, ∃ b : (W \ A : Set V), h a = b ∧ g b = a := fun a ha =>
    ⟨(hout a ha).choose, dif_neg ha, (hout a ha).choose_spec⟩
  have h12 : ∀ a ∈ D, ∀ a' ∉ D, h a ≠ h a' := fun a ha a' ha' e => by
    obtain ⟨b, hb, hgb⟩ := h2 a' ha'
    rw [h1 a ha, hb] at e
    refine ha' ?_
    have h3 : gf a = a' := Subtype.ext (by
      rw [← hgb]
      exact congrArg g (Subtype.ext e))
    exact h3 ▸ hstep a ha
  have hinj : Function.Injective h := by
    intro a a' e
    by_cases ha : a ∈ D <;> by_cases ha' : a' ∈ D
    · rw [h1 a ha, h1 a' ha'] at e
      exact hf e
    · exact absurd e (h12 a ha a' ha')
    · exact absurd e.symm (h12 a' ha' a ha)
    · obtain ⟨b, hb, hgb⟩ := h2 a ha
      obtain ⟨b', hb', hgb'⟩ := h2 a' ha'
      rw [hb, hb'] at e
      exact Subtype.ext (by rw [← hgb, ← hgb', Subtype.ext e])
  have hadj : ∀ a : A, G.Adj (a : V) (h a) ∧ h a ∈ W \ A := fun a => by
    by_cases ha : a ∈ D
    · rw [h1 a ha]
      exact ⟨hfadj a, hf' a⟩
    · obtain ⟨b, hb, hgb⟩ := h2 a ha
      rw [hb, ← hgb]
      exact ⟨(hgadj b).symm, b.2⟩
  obtain ⟨m, hm⟩ := exists_matching_of_injective hinj (fun a => (hadj a).1) fun a => (hadj a).2.2
  have e : A ∪ Set.range h = W := by
    ext v
    constructor
    · rintro (hv | ⟨a, rfl⟩)
      · exact hAW hv
      · exact (hadj a).2.1
    · intro hv
      by_cases hvA : v ∈ A
      · exact Or.inl hvA
      · right
        let b : (W \ A : Set V) := ⟨v, hv, hvA⟩
        by_cases hb : (⟨g b, hg' b⟩ : A) ∈ D
        · obtain ⟨a, ha, hab⟩ := hiff b hb
          exact ⟨a, by rw [h1 a ha, hab]⟩
        · obtain ⟨b', hb', hgb'⟩ := h2 _ hb
          exact ⟨_, by rw [hb', hg hgb']⟩
  rw [e] at hm
  exact ⟨m, hm⟩

/-- A matching that covers `A` gives Hall's condition on `A`, because partners are distinct. -/
theorem IsMatchingOn.hall {m : V → V} (hm : IsMatchingOn G W m) (hA : A ⊆ W)
    (hlf : ∀ a ∈ A, {b | G.Adj a b}.Finite) : Hall G A := by
  classical
  intro E hE
  have h1 : (E.image m).card = E.card := Finset.card_image_of_injOn fun x hx y hy h =>
    hm.inj (hA (hE x hx)) (hA (hE y hy)) h
  rw [← h1, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact ⟨x, hx, hm.adj x (hA (hE x hx))⟩
  · have e : {y | ∃ x ∈ E, G.Adj x y} = ⋃ x ∈ E, {y | G.Adj x y} := by
      ext y
      simp
    rw [e]
    exact E.finite_toSet.biUnion fun x hx => hlf x (hE x hx)

end Graphs

/-! ### Labels for the edges of a matching -/

section Labels

variable {V ι : Type*} [TopologicalSpace V] {h : ι → PartialHomeomorph V V}

/-- **Choosing a label and a direction** (proof of Corollary 9.2). For each edge of an ordinary matching
one label and one direction are chosen. The set `P i` consists of the initial vertices with label `i`. -/
theorem exists_cover_of_matching {W : Set V} {m : V → V} (hm : IsMatchingOn (labelGraph h) W m) :
    ∃ P, IsOrdinaryCover h W P := by
  classical
  -- the choice, for each unordered edge
  have h1 : ∀ e : Sym2 V, ∃ q : Option (ι × V), ∀ v ∈ W, e = s(v, m v) →
      ∃ i u, q = some (i, u) ∧ u ∈ (h i).source ∧ s(u, h i u) = e := by
    intro e
    by_cases he : ∃ v ∈ W, e = s(v, m v)
    · obtain ⟨v, hv, rfl⟩ := he
      obtain ⟨_, ⟨i, hi, e⟩ | ⟨i, hi, e⟩⟩ := hm.adj v hv
      · exact ⟨some (i, v), fun _ _ _ => ⟨i, v, rfl, hi, by rw [e]⟩⟩
      · exact ⟨some (i, m v), fun _ _ _ => ⟨i, m v, rfl, hi, by rw [e, Sym2.eq_swap]⟩⟩
    · exact ⟨none, fun v hv h => absurd ⟨v, hv, h⟩ he⟩
  choose q hq using h1
  let P : ι → Set V := fun i => {u | u ∈ W ∧ q s(u, m u) = some (i, u)}
  have hP : ∀ i u, u ∈ P i → u ∈ (h i).source ∧ h i u = m u := by
    rintro i u ⟨hu, hqu⟩
    obtain ⟨j, w, h2, h3, h4⟩ := hq _ u hu rfl
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj (hqu.symm.trans h2))
    exact ⟨h3, (Sym2.congr_right.1 h4)⟩
  have hswap : ∀ v ∈ W, s(m v, m (m v)) = s(v, m v) := fun v hv => by
    rw [hm.invol v hv, Sym2.eq_swap]
  -- a vertex in a piece determines the piece
  have hpiece : ∀ i b v, v ∈ piece h P (i, b) → v ∈ W ∧
      q s(v, m v) = some (i, if b then v else m v) := by
    rintro i (_ | _) v hv
    · obtain ⟨u, hu, rfl⟩ := hv
      have h2 := (hP i u hu).2
      have h3 : m (h i u) = u := by rw [h2, hm.invol u hu.1]
      refine ⟨by rw [h2]; exact hm.mem u hu.1, ?_⟩
      rw [h3, h2, Sym2.eq_swap]
      exact hu.2
    · exact ⟨hv.1, hv.2⟩
  refine ⟨P, ⟨fun i u hu => (hP i u hu).1, ?_, ?_⟩⟩
  · rintro v ⟨i, b⟩ ⟨j, d⟩ hs ht
    obtain ⟨hv, h2⟩ := hpiece i b v hs
    obtain ⟨_, h3⟩ := hpiece j d v ht
    obtain ⟨rfl, h4⟩ := Prod.ext_iff.1 (Option.some.inj (h2.symm.trans h3))
    have hne := hm.ne hv
    cases b <;> cases d
    · rfl
    · exact absurd h4 hne
    · exact absurd h4.symm hne
    · rfl
  · intro v hv
    obtain ⟨i, u, h2, h3, h4⟩ := hq _ v hv rfl
    rcases Sym2.eq_iff.1 h4 with ⟨rfl, _⟩ | ⟨rfl, h5⟩
    · exact ⟨(i, true), hv, h2⟩
    · exact ⟨(i, false), m v, ⟨hm.mem v hv, by rw [hswap v hv]; exact h2⟩, h5⟩

/-- **The partner function of a matching along labels.** -/
theorem IsOrdinaryCover.exists_matching (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) {A : Set V}
    {P : ι → Set V} (hP : IsOrdinaryCover h A P) :
    ∃ m, IsMatchingOn (labelGraph h) {v | ∃ s, v ∈ piece h P s} m := by
  classical
  let move : ι × Bool → V → V := fun s v => if s.2 then h s.1 v else (h s.1).symm v
  let m : V → V := fun v => if hv : ∃ s, v ∈ piece h P s then move hv.choose v else v
  have hm : ∀ s v, v ∈ piece h P s → m v = move s v := by
    intro s v hv
    have h1 : ∃ s, v ∈ piece h P s := ⟨s, hv⟩
    have h2 : m v = move h1.choose v := dif_pos h1
    rw [h2, hP.unique v _ _ h1.choose_spec hv]
  have h1 : ∀ i u, u ∈ P i → m u = h i u := fun i u hu => hm (i, true) u hu
  have h2 : ∀ i u, u ∈ P i → m (h i u) = u := fun i u hu =>
    (hm (i, false) (h i u) ⟨u, hu, rfl⟩).trans ((h i).left_inv (hP.sub i hu))
  have hadj : ∀ i u, u ∈ P i → (labelGraph h).Adj u (h i u) := fun i u hu =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨(hne i u (hP.sub i hu)).symm, Or.inl ⟨i, hP.sub i hu, rfl⟩⟩
  refine ⟨m, ⟨?_, ?_, ?_⟩⟩
  · rintro v ⟨⟨i, _ | _⟩, hv⟩
    · obtain ⟨u, hu, rfl⟩ := hv
      rw [h2 i u hu]
      exact ⟨(i, true), hu⟩
    · rw [h1 i v hv]
      exact ⟨(i, false), v, hv, rfl⟩
  · rintro v ⟨⟨i, _ | _⟩, hv⟩
    · obtain ⟨u, hu, rfl⟩ := hv
      rw [h2 i u hu]
      exact (hadj i u hu).symm
    · rw [h1 i v hv]
      exact hadj i v hv
  · rintro v ⟨⟨i, _ | _⟩, hv⟩
    · obtain ⟨u, hu, rfl⟩ := hv
      rw [h2 i u hu, h1 i u hu]
    · rw [h1 i v hv, h2 i v hv]

/-- With finitely many labels each vertex has finitely many neighbors. -/
theorem labelGraph_finite [Finite ι] (h : ι → PartialHomeomorph V V) (v : V) :
    {w | (labelGraph h).Adj v w}.Finite := by
  refine (Set.finite_range fun s : ι × Bool => if s.2 then h s.1 v else (h s.1).symm v).subset ?_
  rintro w ⟨_, ⟨i, _, rfl⟩ | ⟨i, hw, rfl⟩⟩
  · exact ⟨(i, true), rfl⟩
  · exact ⟨(i, false), (h i).left_inv hw⟩

end Labels

end Paper1
