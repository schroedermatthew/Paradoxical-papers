import Paper2.Signed
import Paper2.ClopenCB

noncomputable section
open Classical
namespace Paper2.Graph
variable {V I : Type*} [TopologicalSpace V] [Fintype I]
  {G : Graph V I} {d : ℕ} {w : V → I → ℤ}

/-- Shift a signed load by a constant on every present edge. -/
theorem shift (hd : G.Regular d) (hw : G.Signed w) {q r : ℕ}
    (h : ∀ x i, -(q : ℤ) ≤ r * w x i) :
    ∃ f : V → I → ℕ, G.Valid f ∧ IsLocallyConstant f ∧
      ∀ x, ((∑ i, f x i : ℕ) : ℤ) = q * (d : ℤ) + r * ∑ i, w x i := by
  let f := fun x i => ((q:ℤ) * G.unitLoad x i + r * w x i).toNat
  refine ⟨f,⟨?_,?_⟩, G.lc_unit.comp₂ hw.lc
    (fun u v i => ((q:ℤ) * u i + r * v i).toNat),?_⟩
  · intro x i hx
    simp [f,hw.off _ _ hx,G.valid_unit.off _ _ hx]
  · intro x i hx
    simp [f,hw.symm _ _ hx,G.valid_unit.symm _ _ hx]
  · intro x
    have hn (i : I) : 0 ≤ (q:ℤ) * G.unitLoad x i + r * w x i := by
      by_cases hx : x ∈ G.active i
      · simp only [unitLoad,ite_eq_left hx,Nat.cast_one,mul_one]
        exact neg_le_iff_add_nonneg'.mp (h x i)
      · simp [G.valid_unit.off _ _ hx,hw.off _ _ hx]
    rw [Nat.cast_sum]
    simp only [f,Int.toNat_of_nonneg (hn _),Finset.sum_add_distrib,
      ← Finset.mul_sum,← Nat.cast_sum,hd x]

theorem offers_of_sign {A : Set V} (hd : G.Regular d) (hw : G.Signed w)
    (hp : ∀ x ∈ A, 1 ≤ ∑ i, w x i)
    (hn : ∀ x ∉ A, (∑ i, w x i) ≤ -1)
    {k q r : ℕ} (hk : k = q*d + r) (h : ∀ x i, -(q : ℤ) ≤ r * w x i) :
    ∃ f, G.Offers A f k := by
  obtain ⟨f,hf,hl,he⟩ := shift hd hw h
  refine ⟨f,⟨hf,hl,?_,?_⟩⟩
  · intro x hx
    rw [hk,← Int.ofNat_le,he]
    push_cast
    gcongr
    simpa using mul_le_mul_of_nonneg_left (hp x hx) (Int.natCast_nonneg r)
  · intro x hx
    rw [hk,← Int.ofNat_le,he]
    push_cast
    gcongr
    have hz := (hn x hx).trans (by norm_num : (-1:ℤ) ≤ 1)
    simpa using mul_le_mul_of_nonneg_left hz (Int.natCast_nonneg r)

variable [CompactSpace V]

/-- Proposition 2, in terms of slot offers and perfect loads. -/
theorem eventual_matchings (hd : G.Regular d) (hd' : 0 < d)
    (h : ¬ HasInvariantProb G.pairs) :
    ∃ N, ∀ k ≥ N, (∃ a, G.Offers G.left a k) ∧ (∃ b, G.Offers G.leftᶜ b k) ∧
      k ∈ G.baireSpectrum := by
  obtain ⟨w,hw,hp,hn⟩ := polar h
  obtain ⟨A,hA⟩ := hw.bound
  refine ⟨d*((d-1)*A),fun k hk => ?_⟩
  let q := k / d
  let r := k % d
  have he : k = q*d + r := by
    rw [mul_comm,add_comm]
    exact (Nat.mod_add_div k d).symm
  have hr : r < d := Nat.mod_lt k hd'
  have hq : r*A ≤ q := (Nat.mul_le_mul_right A (show r ≤ d-1 by omega)).trans
    ((Nat.le_div_iff_mul_le hd').mpr (by rwa [mul_comm]))
  have hbound (z : ℤ) (hz : -(A:ℤ) ≤ z) : -(q:ℤ) ≤ r * z := by
    have hq' : (r:ℤ) * A ≤ q := by exact_mod_cast hq
    have h' := mul_le_mul_of_nonneg_left hz (Int.natCast_nonneg r)
    rw [mul_neg] at h'
    exact (neg_le_neg hq').trans h'
  obtain ⟨a,ha⟩ := offers_of_sign hd hw hp hn he (fun x i => hbound _ (hA x i).1)
  obtain ⟨b,hb⟩ := offers_of_sign (A := G.leftᶜ) hd hw.neg
    (fun x hx => by simp only [Pi.neg_apply,Finset.sum_neg_distrib]; have := hn x hx; omega)
    (fun x hx => by
      simp only [Pi.neg_apply,Finset.sum_neg_distrib]
      have := hp x (by simpa using hx)
      omega)
    he (fun x i => hbound _ (neg_le_neg (hA x i).2))
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,baire_of_clopen_offers ha hb⟩

theorem cofinite_borel [MeasurableSpace V] [BorelSpace V]
    (hd : G.Regular d) (hd' : 0 < d) (h : ¬ HasInvariantProb G.pairs) :
    (G.borelSpectrum : Set ℕ)ᶜ.Finite := by
  obtain ⟨N,hN⟩ := eventual_matchings hd hd' h
  exact (Set.finite_Iio N).subset fun k hk =>
    lt_of_not_ge fun hle => hk (G.baire_le_borel (hN k hle).2.2)

end Paper2.Graph
