import Paper9.DimCube

/-! Each of the finitely many conjugations expands cubes by at
most a common constant factor. It suffices to bound the lifts of
the finite unit cube and then add them. -/
open Set
open scoped Classical Pointwise
namespace Paper9.Dim
variable {H : Type} [Group H] {N M : Subgroup H} [N.Normal]

variable {I : Type} [Fintype I] (d : Grid N M I)
include d

lemma Grid.bound (S : Finset H) (hs : ∀ s ∈ S, s ∈ M) :
    ∃ r, 0 < r ∧ ∀ s ∈ S, ∃ x, Cube r x ∧ d.χ x = (s : H ⧸ N) := by
  choose f hf using fun s : S => d.onto _ (hs _ s.property)
  obtain ⟨r,p,h⟩ := bound_vectors f
  exact ⟨r,p,fun s u => ⟨_,h ⟨s,u⟩,hf _⟩⟩

lemma Grid.conjugate [M.Normal] (C : Finset H) :
    ∃ a : ℕ, ∀ c ∈ C, ∀ (r : ℕ) (x : I → ℤ), Cube r x →
      ∃ y, Cube (a*r) y ∧ d.χ y = (c : H ⧸ N) * d.χ x * (c : H ⧸ N)⁻¹ := by
  let π := QuotientGroup.mk' N
  let E := {x : I → ℤ | Cube 1 x}
  let : Finite E := (Cube.finite 1).to_subtype
  have step (i : C × E) : ∃ y, d.χ y = π i.1.val * d.χ i.2.val * (π i.1.val)⁻¹ := by
    obtain ⟨u,hu,eq⟩ := d.into i.2.val
    obtain ⟨y,h⟩ := d.onto _ (Subgroup.Normal.conj_mem _ hu i.1.val)
    refine ⟨y,h.trans ?_⟩
    change π (i.1.val * u * i.1.val⁻¹) = _
    rw [map_mul,map_mul,map_inv,show π u = _ from eq]
  choose f hf using step
  obtain ⟨a,_,ha⟩ := bound_vectors f
  refine ⟨a,?_⟩
  intro c hc r
  induction r with
  | zero =>
    intro x h
    have e : x = 0 := by
      funext i
      have k := h i
      change x i = 0
      omega
    refine ⟨0,Cube.zero _,?_⟩
    rw [e,d.zero,mul_one,mul_inv_cancel]
  | succ r ih =>
    intro x h
    obtain ⟨y,z,p,q,rfl⟩ := h.split
    let i : C × E := (⟨c,hc⟩,⟨z,q⟩)
    obtain ⟨t,u,v⟩ := ih y p
    refine ⟨t+f i,by rw [Nat.mul_succ]; exact u.add (ha i),?_⟩
    have w : d.χ (f i) = (c : H ⧸ N) * d.χ z * (c : H ⧸ N)⁻¹ := hf i
    rw [d.add,v,w,d.add,mul_assoc,← mul_assoc (c : H ⧸ N)⁻¹,
      ← mul_assoc (c : H ⧸ N)⁻¹,inv_mul_cancel,one_mul,mul_assoc,mul_assoc,mul_assoc]

end Paper9.Dim
