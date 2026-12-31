import Paper5.ReductionCenters

/-! # Preserving divergence and short routes under the clopen insertion map -/

namespace Paper5.Reduction
open Classical Cayley

variable {G Z : Type} [Group G] {S : Finset G} [TopologicalSpace Z] [MulAction G Z]
  [ContinuousConstSMul G Z]

abbrev SiteData (G : Type) := Bool × (G → ℤ)

def reserved (a : G → SiteData G) := {x | (a x).1 = true}

def flow (a : G → SiteData G) : G → G → ℤ := fun x => (a x).2

structure Solves (S : Finset G) (C k : ℤ) (a : G → SiteData G) : Prop where
  valid : Valid S C (flow a)
  div : ∀ x, divAt S (flow a) x = k

def shift (g : G) (a : G → SiteData G) := fun x => a (g⁻¹*x)

variable {C k : ℤ} {a b : G → SiteData G}

theorem Solves.shifted (h : Solves S C k a) (i : G) : Solves S C k (shift i a) := by
  refine ⟨fun x s hs => ⟨(h.valid (i⁻¹*x) _ hs).1,?_⟩,fun x => h.div (i⁻¹*x)⟩
  change flow a (i⁻¹ * (x*s)) s⁻¹ = -flow a (i⁻¹*x) s
  rw [← mul_assoc]
  exact (h.valid _ _ hs).2

theorem Solves.patch {r : ℕ} (D : Distance S) (N : Set G) (u : G → G → SiteData G)
    (ok : Solves S C k a) (valid : ∀ i ∈ N, Solves S C k (u i))
    (sep : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → 2*r + 1 < D.d i j)
    (same : ∀ i ∈ N, ∀ x, r < D.d i x → u i x = a x)
    (out : ∀ x, (∀ i ∈ N, r < D.d i x) → b x = a x)
    (inside : ∀ i ∈ N, ∀ x, D.d i x ≤ r → b x = u i x) :
    Solves S C k b := by
  have one (i) (hi : i ∈ N) (x) (hx : D.d i x ≤ r + 1) : b x = u i x := by
    by_cases h : D.d i x ≤ r
    · exact inside _ hi _ h
    rw [same _ hi _ (lt_of_not_ge h)]
    apply out
    intro j hj
    by_cases e : i = j
    · subst j; omega
    have le := D.triangle i x j
    rw [D.symm x j] at le
    have := sep i hi j hj e
    omega
  have at_x (x : G) : ∃ w, Solves S C k w ∧ b x = w x := by
    by_cases h : ∃ i ∈ N, D.d i x ≤ r
    · obtain ⟨i,hi,l⟩ := h
      exact ⟨u i,valid i hi,inside _ hi _ l⟩
    exact ⟨a,ok,out x (fun i hi => lt_of_not_ge fun l => h ⟨i,hi,l⟩)⟩
  refine ⟨fun x t ht => ?_,fun x => ?_⟩
  · have edge : ∃ w, Solves S C k w ∧ b x = w x ∧ b (x*t) = w (x*t) := by
      by_cases h : ∃ i ∈ N, D.d i x ≤ r
      · obtain ⟨i,hi,l⟩ := h
        exact ⟨u i,valid i hi,inside _ hi _ l,one _ hi _
          ((D.triangle i x _).trans (Nat.add_le_add l (D.step _ _ ht)))⟩
      by_cases q : ∃ i ∈ N, D.d i (x*t) ≤ r
      · obtain ⟨i,hi,l⟩ := q
        have near := D.step x t ht
        rw [D.symm] at near
        exact ⟨u i,valid i hi,one _ hi _ ((D.triangle i (x*t) x).trans (Nat.add_le_add l near)),
          inside _ hi _ l⟩
      exact ⟨a,ok,out _ (fun i hi => lt_of_not_ge fun l => h ⟨i,hi,l⟩),
        out _ (fun i hi => lt_of_not_ge fun l => q ⟨i,hi,l⟩)⟩
    obtain ⟨w,v,e,d⟩ := edge
    simpa only [flow,e,d] using v.valid x t ht
  · obtain ⟨w,v,e⟩ := at_x x
    simpa only [divAt,flow,e] using v.div x

theorem move_route (i : G) {x y : G} {n : ℕ}
    (h : Reach (FreeStep S C (reserved a) (flow a)) n (i⁻¹*x) (i⁻¹*y)) :
    Reach (FreeStep S C (reserved (shift i a)) (flow (shift i a))) n x y := by
  induction n generalizing y with
  | zero => exact mul_left_cancel (show i⁻¹*x = i⁻¹*y from h)
  | succ n ih =>
    rcases h with h|⟨v,h,t⟩
    · exact .inl (ih h)
    obtain ⟨s,u,g,hg,eq,l⟩ := t
    have path := ih (y := i*v) (by rwa [inv_mul_cancel_left])
    have eq' : i*v*g = y := by rw [mul_assoc,eq,mul_inv_cancel_left]
    exact path.next ⟨show i⁻¹*(i*v) ∉ reserved a by rwa [inv_mul_cancel_left],
      u,g,hg,eq',show flow a (i⁻¹*(i*v)) g < C by rwa [inv_mul_cancel_left]⟩

end Paper5.Reduction
