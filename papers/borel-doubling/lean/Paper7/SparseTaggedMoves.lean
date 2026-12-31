import Paper7.CategoryInput

/-! # Paper 7, §13.3. Swapping the tagged and untagged sides

Each generator swaps a chosen left copy with the right copy only on
its moving set. In a regular graph this set is automatically clopen.
At a fixed point choose names for all q neighbors. They remain distinct
nearby, so the generator has no new neighbor available.
-/

noncomputable section
open Function Set Classical Filter
open Paper7.Threshold Paper7.Comeager
open Paper7.Arrays.Example (Γ)
open Paper7.TreeGame (generator)
open scoped Topology
namespace Paper7.Sparse
namespace Tagged
variable {n q : ℕ} {V : Type}

abbrev Space (V : Type) := (Bool × V) ⊕ V

variable [MulAction (Γ n) V]

def exchange (b : Bool) (i : Palette n) : Space V → Space V
  | .inl (a,x) => if a = b then
      (if generator i • x ≠ x then .inr (generator i • x) else .inl (a,x))
      else .inl (a,x)
  | .inr x => if generator i • x ≠ x then .inl (b,generator i • x) else .inr x

theorem twice (b : Bool) (i : Palette n) : Involutive (exchange (V := V) b i) := by
  rintro (⟨a,x⟩ | x)
  · by_cases e : a = b
    · subst a
      by_cases h : generator i • x = x
      · simp [exchange,h]
      · simp [exchange,h,flip_edge,Ne.symm h]
    · simp [exchange,e]
  · by_cases h : generator i • x = x
    · simp [exchange,h]
    · simp [exchange,h,flip_edge,Ne.symm h]

def side : Space V → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem changes (b : Bool) (i : Palette n) (v : Space V) (h : exchange b i v ≠ v) :
    side (exchange b i v) ≠ side v := by
  rcases v with ⟨a,x⟩ | x
  · simp only [exchange] at h ⊢
    split_ifs <;> simp_all [side]
  · simp only [exchange] at h ⊢
    split_ifs <;> simp_all [side]

theorem across (a : Bool) (x y : V) :
    (∃ (b : Bool) (i : Palette n), exchange b i (Sum.inl (a,x)) = Sum.inr y) ↔
      (graph n V).Adj x y := by
  constructor
  · rintro ⟨b,i,h⟩
    simp only [exchange] at h
    split_ifs at h with hb hi
    · have e := Sum.inr.inj h
      exact ⟨e ▸ hi.symm,i,.inl e⟩
  · intro h
    obtain ⟨i,he⟩ := read_edge h.symm
    exact ⟨a,i,by simp [exchange,he,h.1.symm]⟩

variable [TopologicalSpace V] [ContinuousConstSMul (Γ n) V]

theorem continuous (b : Bool) (i : Palette n)
    (cl : IsClopen {x : V | generator i • x ≠ x}) : Continuous (exchange (V := V) b i) := by
  have cs : Continuous (fun x : V => generator i • x) := continuous_const_smul _
  apply continuous_sum_dom.mpr
  constructor
  · apply continuous_prod_of_discrete_left.mpr
    intro a
    change Continuous (fun x : V => if a = b then
      (if generator i • x ≠ x then Sum.inr (generator i • x) else Sum.inl (a,x))
      else Sum.inl (a,x))
    have ca : Continuous (fun x : V => (Sum.inl (a,x) : Space V)) :=
      continuous_inl.comp (continuous_const.prodMk continuous_id)
    exact Continuous.if_const _ (Continuous.if (by rw [cl.frontier_eq]; simp)
      (continuous_inr.comp cs) ca) ca
  · change Continuous (fun x : V => if generator i • x ≠ x then Sum.inl (b,generator i • x)
      else Sum.inr x)
    exact Continuous.if (by rw [cl.frontier_eq]; simp)
      (continuous_inl.comp (continuous_const.prodMk cs)) continuous_inr

theorem moving_clopen [T2Space V] [(graph n V).LocallyFinite]
    (reg : (graph n V).IsRegularOfDegree q) (i : Palette n) :
    IsClopen {x : V | generator i • x ≠ x} := by
  refine ⟨isOpen_compl_iff.mp ?_,isOpen_ne_fun (continuous_const_smul _) continuous_id⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ex : generator i • x = x := not_not.mp hx
  let G := graph n V
  let A := G.neighborFinset x
  have ca (z) : (G.neighborFinset z).card = q := (G.card_neighborFinset_eq_degree z).trans (reg z)
  choose k hk using fun a : A => read_edge ((G.mem_neighborFinset x a.val).mp a.property).symm
  let f := fun a : A => fun z : V => generator (k a) • z
  have cf (a) : Continuous (f a) := continuous_const_smul _
  have near : ∀ᶠ z in 𝓝 x, ∀ a : A, f a z ≠ z ∧ f a z ≠ generator i • z := by
    apply eventually_all.mpr
    intro a
    have e : f a x ≠ x := fun h => ((G.mem_neighborFinset x _).mp a.property).1.symm
      ((hk a).symm.trans h)
    have h₁ : ∀ᶠ z in 𝓝 x, f a z ≠ z := (isOpen_ne_fun (cf a) continuous_id).mem_nhds e
    have h₂ : ∀ᶠ z in 𝓝 x, f a z ≠ generator i • z :=
      (isOpen_ne_fun (cf a) (continuous_const_smul (generator i))).mem_nhds
        (show f a x ≠ generator i • x by rw [ex]; exact e)
    exact h₁.and h₂
  have diff : ∀ᶠ z in 𝓝 x, ∀ a b : A, a ≠ b → f a z ≠ f b z := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    by_cases e : a = b
    · exact Eventually.of_forall fun _ h => (h e).elim
    have ha : f a x ≠ f b x := by
      intro h
      exact e (Subtype.ext ((hk a).symm.trans (h.trans (hk b))))
    have d : ∀ᶠ z in 𝓝 x, f a z ≠ f b z := (isOpen_ne_fun (cf a) (cf b)).mem_nhds ha
    exact d.mono fun _ h _ => h
  filter_upwards [near,diff] with z hz hd
  have inj : Injective (fun a : A => f a z) := fun a b h => by_contra fun e => hd a b e h
  have eq : Finset.univ.image (fun a : A => f a z) = G.neighborFinset z := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
      exact (G.mem_neighborFinset _ _).mpr ⟨(hz a).1.symm,k a,.inl rfl⟩
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,ca]
      exact (ca x).symm.le
  intro h
  have m : generator i • z ∈ G.neighborFinset z :=
    (G.mem_neighborFinset _ _).mpr ⟨Ne.symm h,i,.inl rfl⟩
  rw [← eq] at m
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp m
  exact (hz a).2 ha

end Tagged
end Paper7.Sparse
