import Paper11.NameLoads
import Paper11.Relative
import Paper3.CantorBernstein

/-!
# Paper 11: perfect matchings of Baire class one (Section 13.2)

Two matchings `f` and `g` cover the sides `0` and `1`. The combination of Section 2.1 uses `f` on `X_* = ⋃ (g f)^n (X \ g(Y))` and its image, and `g` elsewhere. Suppose that
the instructions of both matchings are locally constant on each of countably many pieces and that the partners stay in the piece. Then `X_*` is relatively open in
each piece, and all fibers of the combination are countable unions of closed sets.
-/

namespace Paper11

open Set Paper3 Filter Topology ColorGraph

section Block

variable {I : Type*} [Fintype I]

/-- The block rule reads the loads at the other endpoint only for the edges with a positive load. -/
theorem blockInstAt_congr {k : ℕ} {u : I → ℕ} {nb nb' : I → I → ℕ} (h : ∀ i, u i ≠ 0 → nb i = nb' i) : blockInstAt k u nb = blockInstAt k u nb' := by
  funext r
  unfold blockInstAt
  dsimp only
  by_cases hex : ∃ j : Fin (Fintype.card I), prefixSum (fun a => u ((Fintype.equivFin I).symm a)) j ≤ r.val ∧
      r.val < prefixSum (fun a => u ((Fintype.equivFin I).symm a)) j + u ((Fintype.equivFin I).symm j)
  · rw [dite_eq_left hex, dite_eq_left hex]
    have h1 := Classical.choose_spec hex
    rw [h ((Fintype.equivFin I).symm (Classical.choose hex)) fun h2 => by rw [h2] at h1; omega]
  · rw [dite_eq_right hex, dite_eq_right hex]

/-- An instruction uses an edge with a positive load. -/
theorem blockInstAt_pos {k : ℕ} {u : I → ℕ} {nb : I → I → ℕ} {r : Fin k} {i : I} {r' : Fin k} (h : blockInstAt k u nb r = some (i, r')) : u i ≠ 0 := by
  unfold blockInstAt at h
  dsimp only at h
  by_cases hex : ∃ j : Fin (Fintype.card I), prefixSum (fun a => u ((Fintype.equivFin I).symm a)) j ≤ r.val ∧
      r.val < prefixSum (fun a => u ((Fintype.equivFin I).symm a)) j + u ((Fintype.equivFin I).symm j)
  · rw [dite_eq_left hex] at h
    have h1 := Classical.choose_spec hex
    split_ifs at h with ht
    have h2 : (Fintype.equivFin I).symm (Classical.choose hex) = i := congrArg Prod.fst (Option.some.inj h)
    intro h3
    rw [h2, h3] at h1; omega
  · rw [dite_eq_right hex] at h; cases h

end Block

variable {V I : Type*} [TopologicalSpace V] (G : ColorGraph V I)

/-! ### Reading along an edge -/

/-- The partners of the copies over a set stay over this set. -/
def Stays (E : Set V) {k : ℕ} (inst : Inst V I k) : Prop := ∀ x ∈ E, ∀ r c r', inst x r = some (c, r') → G.turn c x ∈ E

/-- The value of a function at the partner of a copy. -/
def along {k : ℕ} {β : Type*} (inst : Inst V I k) (b : β) (φ : V → Fin k → β) (x : V) (r : Fin k) : β :=
  match inst x r with
  | none => b
  | some (c, r') => φ (G.turn c x) r'

variable {G} {E : Set V} {k : ℕ}

theorem along_none {β : Type*} {inst : Inst V I k} {b : β} {φ : V → Fin k → β} {x : V} {r : Fin k} (h : inst x r = none) : along G inst b φ x r = b := by
  rw [along, h]

theorem along_some {β : Type*} {inst : Inst V I k} {b : β} {φ : V → Fin k → β} {x : V} {r : Fin k} {c : I} {r' : Fin k} (h : inst x r = some (c, r')) :
    along G inst b φ x r = φ (G.turn c x) r' := by rw [along, h]

/-- Reading along an edge keeps a function locally constant on the set. -/
theorem relLC_along {β : Type*} {inst : Inst V I k} (h : RelLC E inst) (hs : Stays G E inst) {φ : V → Fin k → β} (hφ : RelLC E φ) (b : β) :
    RelLC E (along G inst b φ) := fun x hx => by
  have h1 : ∀ r : Fin k, ∀ᶠ y in 𝓝[E] x, along G inst b φ y r = along G inst b φ x r := fun r => by
    cases hr : inst x r with
    | none =>
      filter_upwards [h x hx] with y hy
      rw [along_none hr, along_none (by rw [hy, hr])]
    | some v =>
      obtain ⟨c, r'⟩ := v
      have h2 : ∀ᶠ y in 𝓝[E] x, G.turn c y ∈ E := by
        filter_upwards [h x hx, self_mem_nhdsWithin] with y hy hyE
        exact hs y hyE r c r' (by rw [hy, hr])
      have h3 : Tendsto (G.turn c) (𝓝[E] x) (𝓝[E] (G.turn c x)) := tendsto_nhdsWithin_iff.2 ⟨(G.turn c).continuous.continuousAt.mono_left nhdsWithin_le_nhds, h2⟩
      filter_upwards [h x hx, h3.eventually (hφ _ (hs x hx r c r' hr))] with y hy h4
      rw [along_some hr, along_some (by rw [hy, hr]), h4]
  filter_upwards [eventually_all.2 h1] with y hy
  exact funext hy

/-- The block rule gives instructions that are locally constant on the set. -/
theorem relLC_instOfLoad [Fintype I] {ℓ : V → I → ℕ} (h : RelLC E ℓ) (hs : ∀ x ∈ E, ∀ c, ℓ x c ≠ 0 → G.turn c x ∈ E) (k : ℕ) :
    RelLC E (G.instOfLoad k ℓ) := fun x hx => by
  have h1 : ∀ c : I, ∀ᶠ y in 𝓝[E] x, ℓ x c ≠ 0 → ℓ (G.turn c y) = ℓ (G.turn c x) := fun c => by
    by_cases hc : ℓ x c = 0
    · exact Eventually.of_forall fun y h' => absurd hc h'
    · have h2 : ∀ᶠ y in 𝓝[E] x, G.turn c y ∈ E := by
        filter_upwards [h x hx, self_mem_nhdsWithin] with y hy hyE
        exact hs y hyE c (by rw [hy]; exact hc)
      have h3 : Tendsto (G.turn c) (𝓝[E] x) (𝓝[E] (G.turn c x)) := tendsto_nhdsWithin_iff.2 ⟨(G.turn c).continuous.continuousAt.mono_left nhdsWithin_le_nhds, h2⟩
      filter_upwards [h3.eventually (h _ (hs x hx c hc))] with y hy _
      exact hy
  filter_upwards [h x hx, eventually_all.2 h1] with y hy h4
  change blockInstAt k (ℓ y) _ = blockInstAt k (ℓ x) _
  rw [hy]
  exact blockInstAt_congr h4

theorem stays_instOfLoad [Fintype I] {ℓ : V → I → ℕ} (hs : ∀ x ∈ E, ∀ c, ℓ x c ≠ 0 → G.turn c x ∈ E) (k : ℕ) : Stays G E (G.instOfLoad k ℓ) :=
  fun x hx _ c _ hr => hs x hx c (blockInstAt_pos hr)

/-! ### The combination of two matchings -/

section Combine

variable (G) (f g : Inst V I k)

/-- The copy belongs to `(g f)^n (X \ g(Y))`. -/
def InLevel : ℕ → V → Fin k → Prop
  | 0, x, r => G.side x = false ∧ g x r = none
  | n + 1, x, r => G.side x = false ∧ along G g False (along G f False (InLevel n)) x r

/-- The copy belongs to `X_*`. -/
def InStar (x : V) (r : Fin k) : Prop := ∃ n, InLevel G f g n x r

/-- The copy belongs to `f(X_*)`. -/
def InImage (y : V) (r : Fin k) : Prop := along G f False (InStar G f g) y r

open Classical in
/-- **The combined matching.** -/
noncomputable def combine : Inst V I k := fun x r => if (if G.side x = false then InStar G f g x r else InImage G f g x r) then f x r else g x r

variable {G f g}

/-- The equation `X_* = (X \ g(Y)) ⊔ g f(X_*)`. -/
theorem inStar_iff {x : V} (hx : G.side x = false) (r : Fin k) : InStar G f g x r ↔ g x r = none ∨ ∃ c r', g x r = some (c, r') ∧ InImage G f g (G.turn c x) r' := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn.2
    | succ n =>
      cases hr : g x r with
      | none => exact Or.inl rfl
      | some v =>
        obtain ⟨c, r'⟩ := v
        have h1 := hn.2
        rw [along_some hr] at h1
        refine Or.inr ⟨c, r', rfl, ?_⟩
        cases hr' : f (G.turn c x) r' with
        | none => rw [along_none hr'] at h1; exact h1.elim
        | some w =>
          obtain ⟨c', r''⟩ := w
          rw [along_some hr'] at h1
          rw [InImage, along_some hr']; exact ⟨n, h1⟩
  · rintro (h | ⟨c, r', hr, h⟩)
    · exact ⟨0, hx, h⟩
    · cases hr' : f (G.turn c x) r' with
      | none => rw [InImage, along_none hr'] at h; exact h.elim
      | some w =>
        obtain ⟨c', r''⟩ := w
        rw [InImage, along_some hr'] at h
        obtain ⟨n, hn⟩ := h
        exact ⟨n + 1, hx, by rw [along_some hr, along_some hr']; exact hn⟩

/-- **The combination of matchings that cover the two sides is perfect.** -/
theorem combine_isPerfect (hf : G.CoversSide false k f) (hg : G.CoversSide true k g) : G.IsPerfect k (combine G f g) := by
  classical
  have h0 : ∀ {x}, G.side x = false → ∀ r, combine G f g x r = if InStar G f g x r then f x r else g x r := fun {x} hx r => by
    rw [combine]; simp only [hx, ite_true]
  have h1 : ∀ {x}, G.side x = true → ∀ r, combine G f g x r = if InImage G f g x r then f x r else g x r := fun {x} hx r => by
    rw [combine]; simp only [hx, Bool.true_eq_false, ite_false]
  refine ⟨fun x r c r' hr => ?_, fun x r => ?_⟩
  · cases hx : G.side x with
    | false =>
      rw [h0 hx] at hr
      by_cases hs : InStar G f g x r
      · rw [ite_eq_left hs] at hr
        obtain ⟨h2, h3⟩ := hf.1 x r c r' hr
        have h4 : G.side (G.turn c x) = true := by rw [G.changes c x h2, hx]; rfl
        have h5 : InImage G f g (G.turn c x) r' := by rw [InImage, along_some h3, G.invol]; exact hs
        exact ⟨h2, by rw [h1 h4, ite_eq_left h5, h3]⟩
      · rw [ite_eq_right hs] at hr
        obtain ⟨h2, h3⟩ := hg.1 x r c r' hr
        have h4 : G.side (G.turn c x) = true := by rw [G.changes c x h2, hx]; rfl
        have h5 : ¬ InImage G f g (G.turn c x) r' := fun h => hs ((inStar_iff hx r).2 (Or.inr ⟨c, r', hr, h⟩))
        exact ⟨h2, by rw [h1 h4, ite_eq_right h5, h3]⟩
    | true =>
      rw [h1 hx] at hr
      by_cases hs : InImage G f g x r
      · rw [ite_eq_left hs] at hr
        obtain ⟨h2, h3⟩ := hf.1 x r c r' hr
        have h4 : G.side (G.turn c x) = false := by rw [G.changes c x h2, hx]; rfl
        rw [InImage, along_some hr] at hs
        exact ⟨h2, by rw [h0 h4, ite_eq_left hs, h3]⟩
      · rw [ite_eq_right hs] at hr
        obtain ⟨h2, h3⟩ := hg.1 x r c r' hr
        have h4 : G.side (G.turn c x) = false := by rw [G.changes c x h2, hx]; rfl
        have h5 : ¬ InStar G f g (G.turn c x) r' := fun h => by
          rcases (inStar_iff h4 r').1 h with h | ⟨c', r'', h6, h7⟩
          · rw [h3] at h; cases h
          · rw [h3] at h6
            have h8 := Option.some.inj h6
            obtain rfl : c = c' := congrArg Prod.fst h8
            obtain rfl : r = r'' := congrArg Prod.snd h8
            rw [G.invol] at h7; exact hs h7
        exact ⟨h2, by rw [h0 h4, ite_eq_right h5, h3]⟩
  · cases hx : G.side x with
    | false =>
      rw [h0 hx]
      by_cases hs : InStar G f g x r
      · rw [ite_eq_left hs]; exact hf.2 x r hx
      · rw [ite_eq_right hs]
        exact Option.isSome_iff_ne_none.2 fun h => hs ((inStar_iff hx r).2 (Or.inl h))
    | true =>
      rw [h1 hx]
      by_cases hs : InImage G f g x r
      · rw [ite_eq_left hs]
        refine Option.isSome_iff_ne_none.2 fun h => ?_
        rw [InImage, along_none h] at hs; exact hs
      · rw [ite_eq_right hs]; exact hg.2 x r hx

/-- The levels are relatively clopen. -/
theorem relLC_inLevel (hf : RelLC E f) (hg : RelLC E g) (sf : Stays G E f) (sg : Stays G E g) : ∀ n, RelLC E (InLevel G f g n)
  | 0 => (RelLC.of_lc G.side_lc).comb (fun (s : Bool) (v : Fin k → Option (I × Fin k)) (r : Fin k) => s = false ∧ v r = none) hg
  | n + 1 => (RelLC.of_lc G.side_lc).comb (fun (s : Bool) (v : Fin k → Prop) (r : Fin k) => s = false ∧ v r)
    (relLC_along hg sg (relLC_along hf sf (relLC_inLevel hf hg sf sg n) False) False)

/-- `X_*` is relatively open. -/
theorem open_inStar (hf : RelLC E f) (hg : RelLC E g) (sf : Stays G E f) (sg : Stays G E g) (r : Fin k) : ∃ O, IsOpen O ∧ E ∩ {x | InStar G f g x r} = E ∩ O := by
  have h1 : ∀ n, ∃ O, IsOpen O ∧ E ∩ (fun x => InLevel G f g n x r) ⁻¹' {True} = E ∩ O := fun n =>
    ((relLC_inLevel hf hg sf sg n).comp fun v => v r).fiber_eq True
  choose O hO h2 using h1
  refine ⟨⋃ n, O n, isOpen_iUnion hO, ?_⟩
  ext x
  have h3 : ∀ n, x ∈ E → (InLevel G f g n x r ↔ x ∈ O n) := fun n hx => by
    have h4 := Set.ext_iff.1 (h2 n) x
    simp only [mem_inter_iff, hx, true_and, mem_preimage, mem_singleton_iff, eq_iff_iff, iff_true] at h4
    exact h4
  constructor
  · rintro ⟨hx, n, hn⟩
    exact ⟨hx, mem_iUnion.2 ⟨n, (h3 n hx).1 hn⟩⟩
  · rintro ⟨hx, h⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 h
    exact ⟨hx, n, (h3 n hx).2 hn⟩

/-- `f(X_*)` is relatively open. -/
theorem open_inImage (hf : RelLC E f) (hg : RelLC E g) (sf : Stays G E f) (sg : Stays G E g) (r : Fin k) :
    ∃ O, IsOpen O ∧ E ∩ {x | InImage G f g x r} = E ∩ O := by
  have h1 : ∀ n, ∃ O, IsOpen O ∧ E ∩ (fun x => along G f False (InLevel G f g n) x r) ⁻¹' {True} = E ∩ O := fun n =>
    ((relLC_along hf sf (relLC_inLevel hf hg sf sg n) False).comp fun v => v r).fiber_eq True
  choose O hO h2 using h1
  refine ⟨⋃ n, O n, isOpen_iUnion hO, ?_⟩
  ext x
  have h3 : ∀ n, x ∈ E → (along G f False (InLevel G f g n) x r ↔ x ∈ O n) := fun n hx => by
    have h4 := Set.ext_iff.1 (h2 n) x
    simp only [mem_inter_iff, hx, true_and, mem_preimage, mem_singleton_iff, eq_iff_iff, iff_true] at h4
    exact h4
  have h5 : InImage G f g x r ↔ ∃ n, along G f False (InLevel G f g n) x r := by
    cases hr : f x r with
    | none => rw [InImage, along_none hr]; simp only [along_none hr, exists_const]
    | some v =>
      obtain ⟨c, r'⟩ := v
      rw [InImage, along_some hr]; simp only [along_some hr]; exact Iff.rfl
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨n, hn⟩ := h5.1 h
    exact ⟨hx, mem_iUnion.2 ⟨n, (h3 n hx).1 hn⟩⟩
  · rintro ⟨hx, h⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 h
    exact ⟨hx, h5.2 ⟨n, (h3 n hx).2 hn⟩⟩

end Combine

end Paper11
