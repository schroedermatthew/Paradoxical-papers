import FiniteSeries.Kernel

/-! # §3.2. Greedy selection through a decreasing sequence of invariance groups -/

noncomputable section
namespace FiniteSeries
open Set Filter
open scoped Classical

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

variable {Q : Type} [Group Q]
namespace Balls
variable (D : Balls G) (π : G →* Q) (k : ℕ)

/-- Greedy insertion by color with colors numbered from zero. -/
def V (c : X → ℕ) : ℕ → X → Prop
  | 0, _ => False
  | n+1, x => V c n x ∨ c x = n ∧ ∀ t : ↥(D.B k), ¬ V c n (t.val • x)

variable (c : X → ℕ)

theorem measurable_V [MeasurableConstSMul G X] (b : ∀ i, Measurable fun x => c x = i)
    (i : ℕ) : Measurable (D.V k c i) := by
  induction i with
  | zero => exact measurable_const
  | succ n ih =>
    exact ih.or ((b n).and (Measurable.forall fun t : ↥(D.B k) =>
      (ih.comp (measurable_const_smul t.val)).not))

omit [MeasurableSpace X] in
theorem hits {x : X} {i : ℕ} (h : c x < i) : ∃ t ∈ D.B k, D.V k c i (t • x) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases test : ∀ t : ↥(D.B k), ¬ D.V k c i (t.val • x)
    · have eq : c x = i := by
        by_contra ne
        obtain ⟨t,ht,e⟩ := ih (by omega)
        exact test ⟨_,ht⟩ e
      exact ⟨1,D.one _,by rw [one_smul];exact .inr ⟨eq,test⟩⟩
    · push Not at test
      obtain ⟨t,e⟩ := test
      exact ⟨_,t.prop,.inl e⟩

omit [MeasurableSpace X] in
theorem same_color {x : X} {i : ℕ} {t : G} (ht : t ∈ D.B k)
    (h : D.V k c i x) (g : D.V k c i (t • x)) : c (t • x) = c x := by
  induction i with
  | zero => exact False.elim h
  | succ i ih =>
    rcases h with a|⟨a,b⟩ <;> rcases g with d|⟨d,e⟩
    · exact ih a d
    · exact (e ⟨_,D.inv ht⟩ (by simpa using a)).elim
    · exact (b ⟨_,ht⟩ d).elim
    · exact d.trans a.symm

omit [MeasurableSpace X] in
theorem invariant {C : ℕ} (inv : ∀ g ∈ D.K π k C, ∀ x, c (g • x) = c x)
    (i : ℕ) (hi : i ≤ C) (a : G) (ha : a ∈ D.K π k (C-i)) (x : X) :
    D.V k c i (a • x) ↔ D.V k c i x := by
  induction i generalizing a x with
  | zero => exact Iff.rfl
  | succ i ih =>
    have step : C-i = C-(i+1)+1 := by omega
    have prior := ih (by omega) a (D.mono_K π k (by omega) ha) x
    rw [V,V,prior,inv a (D.mono_K π k (by omega) ha)]
    apply or_congr_right
    apply and_congr_right
    intro _
    apply forall_congr'
    intro t
    apply not_congr
    have h' := D.conjugate_K π k _ t.prop ha
    rw [← step] at h'
    have e := ih (by omega) _ h' (t.val • x)
    simpa only [mul_smul, inv_smul_smul] using e

/-- An invariant set meeting each test ball with all tested internal
collisions controlled by one finite subgroup. -/
structure Net (X : Type) [MeasurableSpace X] [MulAction G X] where
  H : Subgroup G
  fin : (↑H : Set G).Finite
  inner : D.Inner H
  V : X → Prop
  meas : Measurable V
  hits : ∀ x, ∃ t ∈ D.B k, V (t • x)
  keep : ∀ a ∈ D.B (5*k), π a = 1 → a ∈ H ∧ ∀ x, V (a • x) ↔ V x
  collision : ∀ t ∈ D.B k, ∀ x, V x → V (t • x) → ∃ h ∈ H, h • x = t • x

theorem net [MeasurableConstSMul G X] (loc : D.Local π) (u : D.Uniform π X) :
    Nonempty (D.Net π k X) := by
  obtain ⟨C,go⟩ := u k
  have fin := D.finite_K π loc k C
  have inn : D.Inner (D.K π k C) := D.inner_closure (D.errors_inner π k C)
  obtain ⟨f,H,b,lt,fix,h,ih,sh,ok⟩ := go _ fin inn (D.normal π _ _)
  obtain ⟨J,j,ij,sub,kj,_⟩ := D.enlarge π loc h ih sh fin inn (D.normal π _ _)
  refine ⟨⟨J,j,ij,D.V k f C,D.measurable_V k f b _,fun x => D.hits k f (lt x),?_,?_⟩⟩
  · exact fun a ha e => ⟨kj (D.short_K π k C ha e),
      D.invariant π k f fix C le_rfl a (D.short_K π k _ ha e)⟩
  · intro t ht x hx hh
    obtain ⟨z,hz,e⟩ := ok t ht x (D.same_color k f ht hx hh)
    exact ⟨z,sub hz,e⟩

end Balls
end FiniteSeries
