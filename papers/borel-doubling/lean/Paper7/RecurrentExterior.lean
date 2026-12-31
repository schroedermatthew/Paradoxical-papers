import Paper7.RecurrentBoundary

/-! # Paper 7 §6.1. Partition and timing of the exterior -/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent.Boundary
variable {V : Finset Γ}

/-- Reaching an exterior from the other side costs at least the length
of its boundary edge before paying for any further step in that half. -/
theorem cross_cost (b : Boundary V) (n : ℕ) {u v : Γ} (hu : b.inner u) (hv : b.outer v) :
    lengthAt n (b.tip⁻¹ * v) + (plan n (level n b.slot)).length ≤ lengthAt n (u⁻¹ * v) := by
  have walk (l : Word) (h : b.outer (u * FreeGroup.mk l)) :
      lengthAt n (b.tip⁻¹ * (u * FreeGroup.mk l)) + (plan n (level n b.slot)).length ≤
        weight n Rule.length l := by
    induction l using List.reverseRecOn with
    | nil =>
      rw [← FreeGroup.one_eq_mk,mul_one,b.opposite] at h
      exact (h hu).elim
    | append_singleton l a ih =>
      rw [show FreeGroup.mk (l++[a]) = FreeGroup.mk l * edge a from rfl,← mul_assoc u] at h ⊢
      rw [weight_append,show weight n Rule.length [a] = (plan n (level n a)).length by
        simp [weight]]
      by_cases e : b.inner (u * FreeGroup.mk l)
      · obtain ⟨eq,rfl⟩ := b.exit e h
        rw [eq,← tip,inv_mul_cancel]
        simp [lengthAt,weight]
      · have le := ih ((b.opposite _).mpr e)
        have bound := triangle n (b.tip⁻¹ * (u * FreeGroup.mk l)) (edge a)
        rw [← mul_assoc b.tip⁻¹]
        have el : lengthAt n (edge a) = (plan n (level n a)).length := by
          simp [lengthAt,weight]
        rw [el] at bound
        omega
  simpa only [lengthAt,FreeGroup.mk_toWord,mul_inv_cancel_left] using
    walk (u⁻¹*v).toWord (by rw [FreeGroup.mk_toWord,mul_inv_cancel_left];exact hv)

theorem earlier (b : Boundary V) (n : ℕ) {u v : Γ} (hu : b.inner u) (hv : b.outer v) :
    lengthAt n (b.tip⁻¹ * v) < lengthAt n (u⁻¹ * v) := by
  have := b.cross_cost n hu hv
  have := length_lower n (level n b.slot)
  omega

theorem other (h : Connected V) {b c : Boundary V} (ne : b ≠ c) : b.inner c.tip := by
  by_contra bad
  obtain ⟨eq,ea⟩ := b.exit (b.covers h c.base_mem) (a := c.slot) ((b.opposite _).mpr bad)
  exact ne (Subtype.ext (Prod.ext eq.symm ea.symm))

theorem unique (h : Connected V) {b c : Boundary V} {v : Γ} (b₁ : b.outer v)
    (c₁ : c.outer v) : b = c := by
  by_contra ne
  exact (b.earlier 0 (other h ne) b₁).asymm (c.earlier 0 (other h (Ne.symm ne)) c₁)

theorem away (h : Connected V) {b : Boundary V} {u : Γ} (own : b.outer u) : u ∉ V :=
  fun hu => (b.opposite _).mp own (b.covers h hu)

theorem partition (h : Connected V) (u : Γ) : u ∉ V ↔ ∃! b : Boundary V, b.outer u := by
  constructor
  · intro out
    obtain ⟨b,hb⟩ := exists_outer h out
    exact ⟨b,hb,fun c hc => unique h hc hb⟩
  · rintro ⟨b,hb,_⟩
    exact away h hb

theorem cost (h : Connected V) {b c : Boundary V} {u : Γ} (own : b.outer u)
    (_ne : b ≠ c) (n i : ℕ) : reveal n (b.tip⁻¹ * u) i < reveal n (c.base⁻¹ * u) i :=
  Nat.add_lt_add_right (b.earlier n (b.covers h c.base_mem) own) _

end Paper7.Recurrent.Boundary

namespace Paper7.Recurrent.Direction.Compass

theorem leaves {V : Finset Γ} {n : ℕ} (D : Compass n) (h : Connected V)
    {x : Z n} (hx : x ∉ freePart n) :
    ∃ b : Boundary V, D.a (b.base⁻¹ • x) = b.slot := by
  by_contra! no
  have inside (k : ℕ) : D.walk x k ∈ V := by
    induction k with
    | zero => exact h.root
    | succ k ih =>
      rw [walk,D.read_walk]
      by_contra outside
      exact no ⟨(_, _),ih,outside⟩ rfl
  let m := V.sup (fun v => v.toWord.length)
  have le : (D.walk x (m+1)).toWord.length ≤ m :=
    Finset.le_sup (f := fun v => v.toWord.length) (inside (m+1))
  rw [D.depth hx] at le
  omega

end Paper7.Recurrent.Direction.Compass