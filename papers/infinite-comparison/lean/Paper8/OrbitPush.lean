import Paper8.RestrictAmenable

/-! §§1.1, 7.2. Push the continuous probability field to a quotient.
Left multiplication by g bijects the fiber over q with the fiber over
π(g)q. The bijection on the kernel coordinate may depend on q. -/

noncomputable section
open Paper8.Tower
namespace Paper8.TopologicallyAmenable

variable {G Q X : Type} [Group G] [Group Q] [TopologicalSpace X] [MulAction G X]

private theorem quotient_coordinates (π : G →* Q) (hs : Function.Surjective π) :
    ∃ e : Q × π.ker ≃ G, (∀ q k, π (e (q,k)) = q) ∧
      ∀ (g : G) (q : Q), ∃ t : π.ker ≃ π.ker,
        ∀ k, e (π g * q,t k) = g * e (q,k) := by
  choose s h using hs
  have hk (x : G) : (s (π x))⁻¹ * x ∈ π.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  let e : Q × π.ker ≃ G :=
    { toFun := fun p => s p.1 * p.2.val
      invFun := fun x => (π x,⟨_,hk x⟩)
      left_inv := by
        rintro ⟨q,k⟩
        have eq : π (s q * k.val) = q := by
          rw [map_mul,h,MonoidHom.mem_ker.mp k.property,mul_one]
        refine Prod.ext eq (Subtype.ext ?_)
        change (s (π (s q * k.val)))⁻¹ * (s q * k.val) = k.val
        rw [eq,inv_mul_cancel_left]
      right_inv := by
        intro x
        exact mul_inv_cancel_left _ _ }
  refine ⟨e,fun q k => ?_,fun g q => ?_⟩
  · change π (s q * k.val) = q
    rw [map_mul,h,MonoidHom.mem_ker.mp k.property,mul_one]
  let a : π.ker := ⟨(s (π g*q))⁻¹ * (g * s q),by
    rw [MonoidHom.mem_ker,map_mul,map_inv,h,map_mul,h,inv_mul_cancel]⟩
  refine ⟨Equiv.mulLeft a,fun k => ?_⟩
  change s (π g*q) * ((s (π g*q))⁻¹ * (g * s q) * k.val) = g * (s q * k.val)
  rw [mul_assoc _ (g * s q),mul_inv_cancel_left,mul_assoc]

private theorem quotient_defect (π : G →* Q) (e : Q × π.ker ≃ G)
    (lift : ∀ (g : G) (q : Q), ∃ t : π.ker ≃ π.ker, ∀ k, e (π g * q,t k) = g * e (q,k))
    (g : G) (u v : Weights G) :
    (∑' q : Q, |compress e u (π g * q) - compress e v q|) ≤
      ∑' z, |u (g * z) - v z| := by
  let t := Equiv.mulLeft g
  have hs : Summable (u ∘ t) := t.summable_iff.mpr u.memℓp.summable_of_one
  have eq (q : Q) : compress e u (π g*q) = ∑' k, (u ∘ t) (e (q,k)) := by
    obtain ⟨p,hp⟩ := lift g q
    change (∑' k, u (e (π g*q,k))) = _
    rw [← p.tsum_eq (fun k => u (e (π g*q,k)))]
    exact tsum_congr (fun k => congrArg u (hp k))
  simp_rw [eq]
  exact contract e hs v.memℓp.summable_of_one

/-- Quotient pushforward of the probabilities in (1). The action on X
is still the original G-action. -/
theorem push (ha : TopologicallyAmenable G X) (π : G →* Q)
    (hs : Function.Surjective π) (L : Finset G) (δ : ℝ) (hδ : 0 < δ) :
    ∃ μ : X → lp (fun _ : Q => ℝ) 1, Continuous μ ∧
      (∀ x h, 0 ≤ μ x h) ∧ (∀ x, ∑' h, μ x h = 1) ∧
      ∀ g ∈ L, ∀ x : X, (∑' h : Q, |μ (g • x) (π g*h) - μ x h|) < δ := by
  obtain ⟨μ,hμ,hn,ht,heq⟩ := ha L δ hδ
  obtain ⟨e,_,lift⟩ := quotient_coordinates π hs
  refine ⟨compress e ∘ μ,(compress_continuous e).comp hμ,
    fun x q => tsum_nonneg (fun k => hn x (e (q,k))),
    fun x => (compress_total e (μ x)).trans (ht x),?_⟩
  intro g hg x
  exact (quotient_defect π e lift g (μ (g • x)) (μ x)).trans_lt (heq g hg x)

end Paper8.TopologicallyAmenable
