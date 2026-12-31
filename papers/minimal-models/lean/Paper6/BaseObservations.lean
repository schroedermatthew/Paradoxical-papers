import Paper6.BaseLimit
import Paper6.MarkActualSecTwo

/-! # Finite observations and projections in §2.1 -/

namespace Paper6.Base
open Set Topology TopologicalSpace Paper5

/-- A single finite test determines the extension on the entire product.
In particular it determines every level set on the closed subspace. -/
theorem finite_observations {T : Type} {D : T → Type} [∀ i, TopologicalSpace (D i)]
    [∀ i, Finite (D i)] [∀ i, DiscreteTopology (D i)]
    {X : Set (∀ i, D i)} (hx : IsClosed X) (f : C(X,ℤ)) :
    (range f).Finite ∧ (∀ k, IsClopen (f ⁻¹' {k})) ∧
    ∃ (F : C((∀ i, D i),ℤ)) (S : Finset T), (∀ x : X, F x.val = f x) ∧
      ∀ x y, (∀ i ∈ S, x i = y i) → F x = F y := by
  obtain ⟨h,c,F,S,e,s,_⟩ := finite_observations_zero hx f
  exact ⟨h,c,F,S,e,s⟩

/-- The final sentence of §2.1 applies to any fixed open condition. -/
theorem eventually_holds {W : Type} [TopologicalSpace W] [CompactSpace W]
    (Y : ℕ → Set W) (hY : ∀ n, IsClosed (Y n))
    (hd : ∀ n, Y (n+1) ⊆ Y n) {O : Set W} (ho : IsOpen O) (h : (⋂ n, Y n) ⊆ O) :
    ∃ n, Y n ⊆ O := by
  by_contra! hn
  have hc (n) : IsClosed (Y n ∩ Oᶜ) := (hY n).inter ho.isClosed_compl
  have ne (n) : (Y n ∩ Oᶜ).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := not_subset.mp (hn n)
    exact ⟨x,hx,hx'⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => Y n ∩ Oᶜ) (fun n => inter_subset_inter (hd n) subset_rfl) ne (hc 0).isCompact hc
  exact (mem_iInter.mp hx 0).2 (h (mem_iInter.mpr fun n => (mem_iInter.mp hx n).1))

variable {Γ W V : Type} [Group Γ] [TopologicalSpace W] [MulAction Γ W]
    [TopologicalSpace V] [MulAction Γ V]

/-- Image of the part of an invariant set inside the domain of π. -/
def projected (A : SubMulAction Γ W) (π : C(A,V))
    (he : ∀ (g : Γ) x, π (g • x) = g • π x) (Y : SubMulAction Γ W) : SubMulAction Γ V where
  carrier := π '' {x : A | x.val ∈ (Y : Set W)}
  smul_mem' := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨g • x,Y.smul_mem _ hx,he _ _⟩

/-- (1), projected form. The projection only needs to be defined on the first
stage, and the same signed constant already works on some projected stage. -/
theorem equation1_projected [CompactSpace W] [CompactSpace V] [MetrizableSpace V]
    [TotallyDisconnectedSpace V] [ContinuousConstSMul Γ V]
    {X : SubMulAction Γ W} {Y : ℕ → SubMulAction Γ W}
    (hY : ∀ n, IsClosed (Y n : Set W))
    (hd : ∀ n, (Y (n+1) : Set W) ⊆ (Y n : Set W))
    (hl : (X : Set W) = ⋂ n, (Y n : Set W))
    (π : C(Y 0,V)) (he : ∀ (g : Γ) x, π (g • x) = g • π x) :
    (projected (Y 0) π he X : Set V) = ⋂ n, (projected (Y 0) π he (Y n) : Set V) ∧
    ∀ m : ℤ, m • (1 : C(projected (Y 0) π he X,ℤ)) ∈ differences Γ (projected (Y 0) π he X) →
      ∃ n, m • (1 : C(projected (Y 0) π he (Y n),ℤ)) ∈
        differences Γ (projected (Y 0) π he (Y n)) := by
  let _ : CompactSpace (Y 0) := isCompact_iff_compactSpace.mp (hY 0).isCompact
  let T := fun n => {x : Y 0 | x.val ∈ (Y n : Set W)}
  have hc (n) : IsClosed (T n) := (hY n).preimage continuous_subtypeVal
  have dec (n) : T (n+1) ⊆ T n := fun _ h => hd n h
  have h : (projected (Y 0) π he X : Set V) =
      ⋂ n, (projected (Y 0) π he (Y n) : Set V) := by
    change π '' (Subtype.val ⁻¹' (X : Set W) : Set (Y 0)) = ⋂ n, π '' T n
    rw [hl,preimage_iInter]
    exact image_inter π T hc dec
  exact ⟨h,equation1 (Y := fun n => projected (Y 0) π he (Y n))
    (fun n => ((hc n).isCompact.image π.continuous).isClosed)
    (fun n => image_mono (dec n)) h⟩

end Paper6.Base
