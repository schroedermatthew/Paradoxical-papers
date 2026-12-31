import Paper7.PairGenerators

/-!
# Paper 7, §8.2. Theorem B(a) from a packing, in the original alphabet

Delete the identity letters inserted to pad the paths. The output word consists
of an optional generator followed by an optional inverse generator, so that the
distance is at most two in the undirected orbit graph.
-/

noncomputable section
open Classical Filter

namespace Paper7.Pairing

variable {J G X : Type*} [Group G] [MulAction G X] {n : ℕ}

def pad (s : J → G) : Option J → G
  | none => 1
  | some j => s j

def erase (w : Word (Option J)) : Word J := (w.1.join, w.2.join)

theorem eval_erase (s : J → G) (w : Word (Option J)) (x : X) :
    eval (moves s) (erase w) x = eval (moves (pad s)) w x := by
  have h : ∀ (i : Option (Option J)) (y : X),
      go (moves s) i.join y = go (moves (pad s)) i y := by
    rintro (_|(_|i)) y <;> simp [Option.join, go, moves, pad]
  have h' : ∀ (i : Option (Option J)) (y : X),
      back (moves s) i.join y = back (moves (pad s)) i y := by
    rintro (_|(_|i)) y <;> simp [Option.join, back, moves, pad]
  simp only [eval, erase, h, h']

theorem pad_gen (s : J → G) (hgen : ∀ u : G, ∃ l : List J, (l.map s).prod = u) :
    ∀ u : G, ∃ l : List (Option J), (l.map (pad s)).prod = u := by
  intro u
  obtain ⟨l,hl⟩ := hgen u
  exact ⟨l.map some, by rw [List.map_map]; exact hl⟩

variable [Fintype J] [LinearOrder J]

local instance padOrder : LinearOrder (Option J) := inferInstanceAs (LinearOrder (WithTop J))

/-- §8.2, B(a), Borel part under the packing hypothesis. -/
theorem theoremB_a_borel [MeasurableSpace X]
    (s : J → G) (hgen : ∀ u : G, ∃ l : List J, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) (h : Packs G X (n+1) n) :
    ∃ w : X → Word J, BorelChoice w ∧ Measurable (fun x => eval (moves s) (w x) x) ∧
      Function.Involutive (fun x => eval (moves s) (w x) x) ∧
      ∀ x, eval (moves s) (w x) x ≠ x := by
  obtain ⟨w,hw,hm,hi,hf⟩ := theoremB_a_of_packs (pad s) none rfl (pad_gen s hgen) hg h
  refine ⟨erase ∘ w, hw.comp erase, ?_⟩
  simp only [Function.comp_apply, eval_erase]
  exact ⟨hm, hi, hf⟩

/-- §8.2, B(a), Baire-one part under the clopen equivalence hypothesis. -/
theorem theoremB_a_baire [TopologicalSpace X]
    (s : J → G) (hgen : ∀ u : G, ∃ l : List J, (l.map s).prod = u)
    (hg : ∀ u : G, Continuous (fun x : X => u • x)) (h : ClopenEquiv G X (n+1) n) :
    ∃ w : X → Word J, (∃ v : ℕ → X → Word J, (∀ m, IsLocallyConstant (v m)) ∧
        ∀ x, ∀ᶠ m in atTop, v m x = w x) ∧
      Function.Involutive (fun x => eval (moves s) (w x) x) ∧
      ∀ x, eval (moves s) (w x) x ≠ x := by
  obtain ⟨w,⟨v,hv,he⟩,hi,hf⟩ :=
    theoremB_a_of_clopen (pad s) none rfl (pad_gen s hgen) hg h
  refine ⟨erase ∘ w, ⟨fun m => erase ∘ v m, fun m => (hv m).comp erase, ?_⟩, ?_⟩
  · intro x
    filter_upwards [he x] with m hm
    exact congrArg erase hm
  · simp only [Function.comp_apply, eval_erase]
    exact ⟨hi, hf⟩

end Paper7.Pairing

