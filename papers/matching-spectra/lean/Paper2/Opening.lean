import Paper2.Paper

/-! Figure 1. One forest simultaneously realizes all three lists in
the opening example. The word list uses actual clopen word pieces. -/
namespace Paper2
namespace Opening

def clopen : AddSubmonoid ℕ where
  carrier := {k | ∃ a c : ℕ, k = 3*a + 7*c}
  zero_mem' := ⟨0,0,rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,c,rfl⟩ ⟨b,d,rfl⟩
    exact ⟨a+b,c+d,by omega⟩

def borel : AddSubmonoid ℕ where
  carrier := {k | ∃ a b c : ℕ, k = 3*a + 5*b + 7*c}
  zero_mem' := ⟨0,0,0,rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,b,c,rfl⟩ ⟨u,v,w,rfl⟩
    exact ⟨a+u,b+v,c+w,by omega⟩

theorem admissible : Admissible 3 clopen borel := by
  refine ⟨⟨1,0,rfl⟩,?_,(Set.finite_Iic 4).subset ?_⟩
  · rintro _ ⟨a,c,rfl⟩
    exact ⟨a,0,c,by omega⟩
  · intro k hk
    change k ≤ 4
    by_contra! h
    apply hk
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h₀ | h₁ | h₂
    · exact ⟨k/3,0,0,by omega⟩
    · exact ⟨(k-7)/3,0,1,by omega⟩
    · exact ⟨(k-5)/3,1,0,by omega⟩

theorem forest : ∃ F : Forest 3 4, F.Realizes clopen borel ∧
    (∀ k, k ∈ F.G.borelSpectrum ∧ k ∉ F.G.clopenSpectrum ↔ k = 5 ∨ k = 8 ∨ k = 11) ∧
    ∀ k, F.G.CopiedWords k := by
  obtain ⟨F,h⟩ := (theorem1 (by decide) _ _).mpr admissible
  refine ⟨F,h,fun k => ?_,fun k => ?_⟩
  · rw [h.edges.perfect,h.clopen]
    exact figure_one k
  · rw [← Graph.mem_wordSpectrum_iff_copiedWords,h.words]
    have h₃ := Nat.setGcd_dvd_of_mem (show 3 ∈ (clopen : Set ℕ) from admissible.1)
    have h₇ := Nat.setGcd_dvd_of_mem (show 7 ∈ (clopen : Set ℕ) from ⟨0,1,rfl⟩)
    have h₁ : Nat.setGcd (clopen : Set ℕ) ∣ 1 := Nat.dvd_sub h₇ (dvd_mul_of_dvd_left h₃ 2)
    exact h₁.trans (one_dvd k)

end Opening
end Paper2
