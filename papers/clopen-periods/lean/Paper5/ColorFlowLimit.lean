import Paper5.ColorFlow
import Paper5.ColorLimit

/-! # The period criterion for retained flows and their products (§12.4) -/

namespace Paper5

open Set TopologicalSpace

variable {Γ W Z : Type*} [Group Γ]

namespace StageLimit

variable [MulAction Γ W] [MulAction Γ Z]

/-- Product with the whole auxiliary space, as an invariant subspace of
the ambient product. -/
def fullProduct (Y : SubMulAction Γ W) (Z : Type*) [MulAction Γ Z] :
    SubMulAction Γ (W × Z) where
  carrier := Prod.fst ⁻¹' (Y : Set W)
  smul_mem' g _ h := Y.smul_mem g h

variable [TopologicalSpace W] [ContinuousConstSMul Γ W]
  [TopologicalSpace Z] [ContinuousConstSMul Γ Z]

theorem fullProduct_period (Y : SubMulAction Γ W) :
    period Γ (fullProduct Y Z) = period Γ (Y × Z) := by
  let i : C(fullProduct Y Z, Y × Z) :=
    ⟨fun x => (⟨x.1.1, x.2⟩, x.1.2),
      ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtypeVal)⟩
  let j : C(Y × Z, fullProduct Y Z) :=
    ⟨fun x => ⟨(x.1.1, x.2), x.1.2⟩,
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩
  exact Nat.dvd_antisymm (period_dvd_of_map i (fun (_ : Γ) _ => rfl))
    (period_dvd_of_map j (fun (_ : Γ) _ => rfl))

theorem product_period [CompactSpace W] [T2Space W] [TotallyDisconnectedSpace W]
    [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z]
    {X : SubMulAction Γ W} {Y : ℕ → SubMulAction Γ W}
    (hY : ∀ n, IsClosed (Y n : Set W))
    (hdec : ∀ n, (Y (n + 1) : Set W) ⊆ (Y n : Set W))
    (hlim : (X : Set W) = ⋂ n, (Y n : Set W))
    {k : ℕ} (hk : ∀ n, k ∣ period Γ (Y n × Z)) (hu : period Γ X ∣ k) :
    period Γ X = k ∧ period Γ (X × Z) = k := by
  have hs : (fullProduct X Z : Set (W × Z)) =
      ⋂ n, (fullProduct (Y n) Z : Set (W × Z)) := by
    change Prod.fst ⁻¹' (X : Set W) = ⋂ n, Prod.fst ⁻¹' (Y n : Set W)
    rw [hlim, preimage_iInter]
  have hd : period Γ (X × Z) ∣ period Γ X :=
    period_dvd_of_map (⟨Prod.fst, continuous_fst⟩ : C(X × Z, X)) (fun (_ : Γ) _ => rfl)
  have hp : period Γ (X × Z) = k := by
    rw [← fullProduct_period]
    apply period_of_stages (Y := fun n => fullProduct (Y n) Z)
      (fun n => (hY n).preimage continuous_fst) (fun n _ hx => hdec n hx) hs
    · intro n
      rw [fullProduct_period]
      exact hk n
    · rw [fullProduct_period]
      exact hd.trans hu
  exact ⟨Nat.dvd_antisymm hu (hp ▸ hd), hp⟩

end StageLimit

namespace FlowSpace

variable {S : Finset Γ} {m M : ℤ}

instance : T2Space (FlowSpace S m M) := by
  unfold FlowSpace
  infer_instance

instance : TotallyDisconnectedSpace (FlowSpace S m M) := by
  unfold FlowSpace
  infer_instance

instance [Countable Γ] : MetrizableSpace (FlowSpace S m M) := by
  unfold FlowSpace
  exact MetrizableSpace.subtype {f : Γ → Γ → Set.Icc (-M) M |
    (∀ x s, s ∉ S → (f x s).1 = 0) ∧
    (∀ x, ∀ s ∈ S, (f (x * s) s⁻¹).1 = -(f x s).1) ∧
    (∀ x, ∑ s ∈ S, (f x s).1 = m)}

/-- Section 12.4. The lower divisibility estimates at finite stages and
the divergence identity (27) give both periods at the limit. -/
theorem retained_periods (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {k : ℕ}
    [TopologicalSpace Z] [MulAction Γ Z] [ContinuousConstSMul Γ Z]
    [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z]
    {X : SubMulAction Γ (FlowSpace S (k : ℤ) M)}
    {Y : ℕ → SubMulAction Γ (FlowSpace S (k : ℤ) M)}
    (hY : ∀ n, IsClosed (Y n : Set (FlowSpace S (k : ℤ) M)))
    (hdec : ∀ n, (Y (n + 1) : Set (FlowSpace S (k : ℤ) M)) ⊆ (Y n : Set _))
    (hlim : (X : Set (FlowSpace S (k : ℤ) M)) = ⋂ n, (Y n : Set _))
    (hb : ∀ n, k ∣ period Γ (Y n × Z)) :
    period Γ X = k ∧ period Γ (X × Z) = k :=
  StageLimit.product_period hY hdec hlim hb (by exact_mod_cast period_dvd hsym X)

end FlowSpace
end Paper5
