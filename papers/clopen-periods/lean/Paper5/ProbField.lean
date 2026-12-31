import Paper5.Interpolate

/-!
# Installing one field of probabilities (§10.4)

We give the value set the discrete topology while making substitutions.
The final coding will use a finite net in a compact convex set.
-/

noncomputable section
namespace Paper5.Insert
open Set Topology TopologicalSpace
open scoped Pointwise

variable {Γ : Type} [Group Γ]

structure DiscreteValue (Γ : Type) where
  val : LOne Γ

instance : TopologicalSpace (DiscreteValue Γ) := ⊥
instance : DiscreteTopology (DiscreteValue Γ) := ⟨rfl⟩

def Field (Γ D : Type) := Γ → D

namespace Field
variable {D : Type}

instance [TopologicalSpace D] : TopologicalSpace (Field Γ D) :=
  inferInstanceAs (TopologicalSpace (Γ → D))
instance [TopologicalSpace D] [CompactSpace D] : CompactSpace (Field Γ D) :=
  inferInstanceAs (CompactSpace (Γ → D))
instance [TopologicalSpace D] [T2Space D] : T2Space (Field Γ D) :=
  inferInstanceAs (T2Space (Γ → D))
instance [TopologicalSpace D] [TotallyDisconnectedSpace D] : TotallyDisconnectedSpace (Field Γ D) :=
  inferInstanceAs (TotallyDisconnectedSpace (Γ → D))
instance [Countable Γ] [TopologicalSpace D] [Finite D] [DiscreteTopology D] : MetrizableSpace (Field Γ D) :=
  inferInstanceAs (MetrizableSpace (Γ → D))

instance : MulAction Γ (Field Γ D) where
  smul g f := fun t => f (g⁻¹ * t)
  one_smul f := funext fun t => congrArg f (by simp)
  mul_smul g h f := funext fun t => congrArg f (by simp [mul_assoc])

omit [Group Γ] in
theorem at_site [TopologicalSpace D] (t : Γ) : Continuous (fun f : Field Γ D => f t) :=
  continuous_apply t

instance [TopologicalSpace D] : ContinuousConstSMul Γ (Field Γ D) :=
  ⟨fun g => continuous_pi fun t => at_site (g⁻¹ * t)⟩

variable {A : Type} [TopologicalSpace A] [MulAction Γ A] [ContinuousConstSMul Γ A]

def code [TopologicalSpace D] (Γ : Type) [Group Γ] [MulAction Γ A] [ContinuousConstSMul Γ A]
    (f : C(A,D)) : C(A,Field Γ D) :=
  ⟨fun x t => f (t⁻¹ • x),continuous_pi fun t => f.continuous.comp (continuous_const_smul t⁻¹)⟩

theorem code_eq [TopologicalSpace D] (f : C(A,D)) (g : Γ) (x : A) :
    code Γ f (g • x) = g • code Γ f x := by
  funext t
  change f (t⁻¹ • g • x) = f ((g⁻¹ * t)⁻¹ • x)
  rw [mul_inv_rev,inv_inv,mul_smul]

end Field

abbrev Values (Γ : Type) := Field Γ (DiscreteValue Γ)

structure Layer (Γ : Type) [Group Γ] where
  tests : Finset Γ
  δ : ℝ
  pos : 0 < δ
  K : Set (LOne Γ)
  compact : IsCompact K
  convex : Convex ℝ K
  prob : ∀ p ∈ K, p.IsProb

namespace Layer

variable (L : Layer Γ)

def Good (r : ℝ) (q : Values Γ) : Prop :=
  (∀ t, (q t).val ∈ L.K) ∧ ∃ b : ℝ, b < (1+r) * L.δ ∧
    ∀ t, ∀ g ∈ L.tests, ‖(q (t*g⁻¹)).val - LOne.move g (q t).val‖ ≤ b

theorem invariant {r : ℝ} {q : Values Γ} (h : L.Good r q) (g : Γ) :
    L.Good r (g • q) := by
  obtain ⟨hk,b,hb,e⟩ := h
  refine ⟨fun t => hk _,b,hb,fun t s hs => ?_⟩
  have h := e (g⁻¹*t) s hs
  rw [mul_assoc] at h
  exact h


theorem weaken {r s : ℝ} (h : r ≤ s) {q : Values Γ} (h₁ : L.Good r q) : L.Good s q := by
  obtain ⟨hk,b,hb,e⟩ := h₁
  exact ⟨hk,b,hb.trans_le (mul_le_mul_of_nonneg_right (by linarith) L.pos.le),e⟩

variable {A : Type} [TopologicalSpace A] [MulAction Γ A] [ContinuousConstSMul Γ A]
  [Infinite Γ]

/-- A separated marker determines a unique local offset on the interpolation
region. Across each test edge the offsets agree unless both weights vanish. -/
theorem offsets {S P : Set Γ} (hs : S.Finite) (sym : ∀ g ∈ S, g⁻¹ ∈ S)
    (hp : P.Finite) {D : Set A} (hd : IsClopen D) (sep : Separated D (P ∪ P * S))
    [TopologicalSpace Γ] [DiscreteTopology Γ] :
    ∃ j : A → Γ, Continuous j ∧ (∀ x ∈ D, ∀ t ∈ P, j (t⁻¹ • x) = t) ∧
      ∀ x, ∀ g ∈ S, (j x ∉ P ∧ j (g • x) ∉ P) ∨ j (g • x) = j x * g⁻¹ := by
  obtain ⟨z,hz⟩ := hp.exists_notMem
  obtain ⟨j,hj,atD,off⟩ := assign (hp.union (hp.mul hs)) hd sep id z
  have hit (x : A) (h : j x ∈ P) : j x • x ∈ D := by
    by_cases e : ∃ t ∈ P ∪ P * S, t • x ∈ D
    · obtain ⟨t,ht,hx⟩ := e
      rw [atD x t ht hx]
      exact hx
    push Not at e
    rw [off x e] at h
    exact (hz h).elim
  refine ⟨j,hj,fun x hx t ht => atD _ t (.inl ht) (by simpa),fun x g hg => ?_⟩
  by_cases a : j x ∈ P
  · exact Or.inr (atD _ _ (.inr (mul_mem_mul a (sym g hg))) (by simpa [mul_smul] using hit _ a))
  by_cases b : j (g • x) ∈ P
  · have e : j x = j (g • x) * g :=
      atD _ _ (.inr (mul_mem_mul b hg)) (by rw [mul_smul]; exact hit _ b)
    right
    rw [e,mul_inv_cancel_right]
  exact Or.inl ⟨a,b⟩


theorem install (q : A → Values Γ) (hq : Continuous q)
    (eq : ∀ (g : Γ) x, q (g • x) = g • q x)
    {r : ℝ} (hr : 0 < r) {p : Values Γ} (hp : L.Good r p)
    {V : Set (Values Γ)} (hV : V ∈ 𝓝 p) :
    ∃ K : Set Γ, K.Finite ∧ ∀ D : Set A, IsClopen D → Separated D K →
      ∃ f : C(A,Values Γ), (∀ (g : Γ) x, f (g • x) = g • f x) ∧
        (∀ x ∈ D, f x ∈ V) ∧ ∀ x, L.Good (r/2) (q x) → L.Good r (f x) := by
  classical
  have cylinder {x : Γ → DiscreteValue Γ} {W : Set (Γ → DiscreteValue Γ)} (hw : W ∈ 𝓝 x) :
      ∃ F : Finset Γ, ∀ y : Γ → DiscreteValue Γ, (∀ t ∈ F, y t = x t) → y ∈ W := by
    rw [nhds_pi,Filter.mem_pi'] at hw
    obtain ⟨F,U,hU,sub⟩ := hw
    refine ⟨F,fun y hy => sub ?_⟩
    intro t ht
    rw [hy t ht]
    exact mem_of_mem_nhds (hU t)
  obtain ⟨F,sub⟩ := cylinder (x := p) (W := V) hV
  obtain ⟨hK,b,hb,e⟩ := hp
  let d := max b ((1+r/2)*L.δ)
  have hd : d < (1+r)*L.δ :=
    max_lt hb (mul_lt_mul_of_pos_right (by linarith) L.pos)
  let ε := ((1+r)*L.δ-d)/4
  have hε : 0 < ε := by unfold ε; linarith
  let S := (L.tests : Set Γ) ∪ (L.tests : Set Γ)⁻¹
  have hs : S.Finite := L.tests.finite_toSet.union L.tests.finite_toSet.inv
  have sym (g : Γ) (hg : g ∈ S) : g⁻¹ ∈ S := by
    rcases hg with h|h
    · exact .inr (by simpa)
    · exact .inl h
  obtain ⟨u,hu,hI,hF,hedge⟩ := ramp hs sym F.finite_toSet hε
  let P := {t | u t ≠ 0}
  refine ⟨P ∪ P*S,hu.union (hu.mul hs),fun D hD sep => ?_⟩
  let _ : TopologicalSpace Γ := ⊥
  let _ : DiscreteTopology Γ := ⟨rfl⟩
  obtain ⟨j,hj,hfix,hj'⟩ := offsets hs sym hu hD sep
  let mix : Γ × DiscreteValue Γ → DiscreteValue Γ :=
    fun z => ⟨blend (u z.1) (p z.1).val z.2.val⟩
  let a : C(A,DiscreteValue Γ) := ⟨fun x => mix (j x,q x 1),
    (continuous_of_discreteTopology (f := mix)).comp (hj.prodMk ((Field.at_site 1).comp hq))⟩
  refine ⟨Field.code Γ a,Field.code_eq a,fun x hx => sub _ ?_,fun x h => ?_⟩
  · intro t ht
    have h₁ := hF t ht
    change mix (j (t⁻¹ • x), q (t⁻¹ • x) 1) = p t
    rw [hfix _ hx _ (by change u t ≠ 0; rw [h₁]; norm_num)]
    simp [mix,blend,h₁]
  obtain ⟨hk,c,hc,err⟩ := h
  have ht (t : Γ) : q (t⁻¹ • x) 1 = q x t := by
    rw [eq]
    change q x ((t⁻¹)⁻¹ * 1) = _
    simp
  refine ⟨fun t => ?_,d+2*ε,by unfold ε; linarith,fun t g hg => ?_⟩
  · change blend (u (j (t⁻¹ • x))) _ (q (t⁻¹ • x) 1).val ∈ L.K
    rw [ht]
    exact L.convex (hK _) (hk _) (hI _).1 (sub_nonneg.mpr (hI _).2) (by ring)
  let y := t⁻¹ • x
  have h₂ : ‖(q x (t*g⁻¹)).val - LOne.move g (q x t).val‖ ≤ d :=
    (err _ _ hg).trans (hc.le.trans (le_max_right _ _))
  change ‖(a ((t*g⁻¹)⁻¹ • x)).val - LOne.move g (a y).val‖ ≤ _
  have h₃ : q (g • y) 1 = q x (t*g⁻¹) := by
    simpa [mul_inv_rev,mul_smul,y] using ht (t*g⁻¹)
  rw [mul_inv_rev, inv_inv, mul_smul]
  change ‖blend (u (j (g • y))) (p (j (g • y))).val (q (g • y) 1).val -
    LOne.move g (blend (u (j y)) (p (j y)).val (q (t⁻¹ • x) 1).val)‖ ≤ _
  rw [h₃,ht]
  rcases hj' y g (.inl hg) with ⟨h₀,h₁⟩|he
  · have hz : u (j y) = 0 := not_not.mp h₀
    have hz' : u (j (g • y)) = 0 := not_not.mp h₁
    simpa [hz,hz',blend] using h₂.trans (show d ≤ d + 2*ε by linarith)
  · rw [he]
    exact error_blend (L.prob _ (hK _)) (L.prob _ (hk _)) (hI _)
      (hedge _ _ (sym g (.inl hg))) ((e _ _ hg).trans (le_max_left _ _)) h₂

end Layer
end Paper5.Insert
