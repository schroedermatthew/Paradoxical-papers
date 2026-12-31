import Paper7.GreedyReroot

/-! # Paper 7, §4.3. Lifting a radius bound through a Borel cover

Keep the original action on Y separate from the new color involutions.
They may generate strictly smaller orbits. -/

noncomputable section
open Function Set Classical Paper7.Threshold
open Paper7.TreeGame (X Within generator as_word products)
open Paper7.Arrays.Example (Γ)
namespace Paper7.Arrows.Painting

variable {n d : ℕ} {Y : Type} [MeasurableSpace Y] {u : Rule Y n} (p : Painting u)

def applyWord (g : Γ n) (x : Y) : Y :=
  letI := p.action
  g • x

theorem inj (g : Γ n) : Injective (p.applyWord g) := by
  let := p.action
  exact MulAction.injective g

theorem follow (nl : ∀ a, a.1 ≠ (u a).1) (g : Γ n) (x : Y) :
    p.tree nl (p.applyWord g x) = g • p.tree nl x := p.tree_equivariant nl g x

variable [MulAction (Γ n) Y]

def CostTwo : Prop := ∀ i x, ∃ w : List (Palette n),
  w.length ≤ 2 ∧ (w.map generator).prod • x = p.flip i x

theorem cost (hc : p.CostTwo) (w : List (Palette n)) (x : Y) :
    ∃ v : List (Palette n), v.length ≤ 2*w.length ∧
      (v.map generator).prod • x = p.applyWord (w.map generator).prod x := by
  have e (i : Palette n) (g : Γ n) : p.applyWord (generator i * g) x = p.flip i (p.applyWord g x) := by
    let := p.action
    change (generator i * g) • x = p.flip i (g • x)
    rw [mul_smul,p.one_step]
  induction w with
  | nil =>
    have a : p.applyWord 1 x = x := by
      let := p.action
      exact one_smul _ x
    exact ⟨[],by simp,by simp [a]⟩
  | cons i w ih =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := hc i (p.applyWord (w.map generator).prod x)
    refine ⟨b ++ a,by rw [List.length_append,List.length_cons];omega,?_⟩
    rw [List.map_append,List.prod_append,mul_smul,ea,eb,List.map_cons,List.prod_cons,e]

variable [MeasurableEq Y]

theorem lift_exact (nl : ∀ a, a.1 ≠ (u a).1) (hc : p.CostTwo)
    {f : X n → X n} (h : Within n d f) :
    ∃ F : Y → Y, Within n (2*d) F ∧ range F = p.tree nl ⁻¹' range f := by
  let := Arrays.Example.countable n
  obtain ⟨w,_,hm,hp,he⟩ := Lists.first_move
    (fun g => (continuous_const_smul g).measurable) h.1 (S := products n d) h.moves
  let φ := p.tree nl
  let F (x : Y) := p.applyWord (w (φ x)) x
  have eq (x : Y) : φ (F x) = f (φ x) := (p.follow nl _ x).trans (he (φ x))
  have rp : range F = φ ⁻¹' range f := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨φ z,(eq z).symm⟩
    · rintro ⟨y,hy⟩
      have a : φ (p.applyWord (w y)⁻¹ x) = y := by
        unfold φ at hy ⊢
        rw [p.follow,← hy,← he y,inv_smul_smul]
      refine ⟨p.applyWord (w y)⁻¹ x,?_⟩
      unfold F
      rw [a]
      let := p.action
      change w y • ((w y)⁻¹ • x) = x
      exact smul_inv_smul _ _
  refine ⟨F,⟨?_,?_,?_,?_⟩,rp⟩
  · exact Ordering.measurable_switch (a := w ∘ φ)
      (fun g => (hm g).preimage (p.measurable_tree nl)) p.applyWord p.measurable_move
  · intro x y e
    have a := h.2.1 ((eq x).symm.trans ((congrArg φ e).trans (eq y)))
    unfold F at e
    rw [a] at e
    exact p.inj _ e
  · intro x
    obtain ⟨g,hg⟩ := h.2.2.1 (φ x)
    obtain ⟨a,rfl⟩ := as_word g
    obtain ⟨v,_,ev⟩ := p.cost hc a x
    refine ⟨(v.map generator).prod,?_⟩
    rintro ⟨y,ey⟩
    apply hg
    exact ⟨φ y,(eq y).symm.trans ((congrArg φ (ey.trans ev)).trans (p.follow nl _ _))⟩
  · intro x
    have hp' := hp (φ x)
    rw [products,Set.Finite.mem_toFinset] at hp'
    obtain ⟨a,ha,ea⟩ := hp'
    obtain ⟨v,hv,ev⟩ := p.cost hc a x
    exact ⟨v,hv.trans (Nat.mul_le_mul_left _ ha),ev.trans (congrArg (fun g => p.applyWord g x) ea)⟩

theorem lift (nl : ∀ a, a.1 ≠ (u a).1) (hc : p.CostTwo)
    {f : X n → X n} (h : Within n d f) :
    ∃ F : Y → Y, Within n (2*d) F := by
  obtain ⟨F,hF,_⟩ := p.lift_exact nl hc h
  exact ⟨F,hF⟩

end Paper7.Arrows.Painting
