import Paper5.ExteriorPrescribe

/-! # Reading a prescribed edge from either endpoint -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley

variable {G Z : Type} [Group G] {S : Finset G} {k : ℕ} {H : ℤ}
  {J : ℕ → Shape G} {P : Z → Set (Mark G)} {F : ℕ → Space S k H}

theorem touches (sym : ∀ s ∈ S, s⁻¹ ∈ S) {g : Z → G → G → ℤ}
    (vg : ∀ z, Valid S H (g z))
    (copy : ∀ z p, p ∈ P z → ∀ v ∈ (J p.2).B, ∀ s ∈ S, g z (p.1*v) s = ((F p.2).val v s).val)
    {z : Z} {p : Mark G} (hp : p ∈ P z) {x s : G} (hs : s ∈ S)
    (hx : x ∈ hole J p.1 p.2 ∨ x*s ∈ hole J p.1 p.2) :
    g z x s = ((F p.2).val (p.1⁻¹*x) s).val := by
  have at_vertex (v : G) (hv : v ∈ hole J p.1 p.2) (t : G) (ht : t ∈ S) :
      g z v t = ((F p.2).val (p.1⁻¹*v) t).val := by
    obtain ⟨u,hu,rfl⟩ := (mem_hole J _ _ _).mp hv
    rw [copy z p hp _ hu _ ht,inv_mul_cancel_left]
  rcases hx with h|h
  · exact at_vertex _ h _ hs
  have e := at_vertex _ h _ (sym s hs)
  rw [(vg z x s hs).2,← mul_assoc,(F p.2).property.2.1 _ _ hs] at e
  exact neg_inj.mp e

variable [MulAction G Z]

theorem translate_spot (eqv : ∀ (a : G) z x i, (x,i) ∈ P (a • z) ↔ (a⁻¹*x,i) ∈ P z)
    (a : G) (z : Z) (p : Mark G) (x : G) :
    p ∈ spots J (P (a • z)) x ↔ (a⁻¹*p.1,p.2) ∈ spots J (P z) (a⁻¹*x) := by
  rcases p with ⟨u,i⟩
  simp [spots,hole,mem_copy,eqv,mul_assoc]

theorem translate_region (eqv : ∀ (a : G) z x i, (x,i) ∈ P (a • z) ↔ (a⁻¹*x,i) ∈ P z)
    (a : G) (z : Z) (x : G) :
    x ∈ region J (P (a • z)) ↔ a⁻¹*x ∈ region J (P z) := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨_,(translate_spot (J := J) eqv a z p x).mp h⟩
  · rintro ⟨⟨u,i⟩,h⟩
    refine ⟨(a*u,i),(translate_spot (J := J) eqv a z (a*u,i) x).mpr ?_⟩
    simpa [spots] using h

theorem translate_prescription (sym : ∀ s ∈ S, s⁻¹ ∈ S) {g : Z → G → G → ℤ}
    (vg : ∀ z, Valid S H (g z))
    (copy : ∀ z p, p ∈ P z → ∀ v ∈ (J p.2).B, ∀ s ∈ S, g z (p.1*v) s = ((F p.2).val v s).val)
    (out : ∀ z x, x ∉ region J (P z) → ∀ s ∈ S, x*s ∉ region J (P z) → g z x s = 0)
    (eqv : ∀ (a : G) z x i, (x,i) ∈ P (a • z) ↔ (a⁻¹*x,i) ∈ P z)
    (a : G) (z : Z) (x s : G) (hs : s ∈ S) : g (a • z) x s = g z (a⁻¹*x) s := by
  have e (p : Mark G) (hp : p ∈ P (a • z))
      (h : x ∈ hole J p.1 p.2 ∨ x*s ∈ hole J p.1 p.2) :
      g (a • z) x s = g z (a⁻¹*x) s := by
    have hm : (a⁻¹*p.1,p.2) ∈ P z := (eqv _ _ _ _).mp hp
    rw [touches sym vg copy hp hs h,touches sym vg copy hm hs]
    · simp [mul_assoc]
    rcases h with h|h
    · exact Or.inl ((translate_spot (J := J) eqv a z p x).mp ⟨hp,h⟩).2
    · rw [mul_assoc]
      exact Or.inr ((translate_spot (J := J) eqv a z p (x*s)).mp ⟨hp,h⟩).2
  by_cases h : x ∈ region J (P (a • z))
  · obtain ⟨p,hp,h⟩ := h
    exact e p hp (.inl h)
  by_cases h' : x*s ∈ region J (P (a • z))
  · obtain ⟨p,hp,h'⟩ := h'
    exact e p hp (.inr h')
  rw [out _ _ h _ hs h',out _ _ (mt (translate_region (J := J) eqv a z x).mpr h) _ hs]
  rw [mul_assoc]
  exact mt (translate_region (J := J) eqv a z (x*s)).mpr h'

end Paper5.Reduction.Shapes
