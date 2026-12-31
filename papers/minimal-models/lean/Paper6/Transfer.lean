import Paper6.SharedPath
import Paper6.UniqueLifts
import Paper5.ColorLimit

/-! # Moving just the finite implication (25) to an approximation (§10.3)
No forest or graph is required on any approximating space. -/

namespace Paper6.Ray
open Set Filter Topology Paper5 Paper5.StageLimit
variable {Γ W : Type} [Group Γ] [TopologicalSpace W] [MulAction Γ W]
  [ContinuousConstSMul Γ W] {m k h : ℕ} [NeZero k]
  (φ : FreeGroup (Fin m) →* Γ)

theorem open_many (I : C(W,ℤ)) (A : ZMod k → C(W,ℤ)) (h : ℕ) :
    IsOpen {x | Many φ I A h x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have localEq (f : C(W,ℤ)) : ∀ᶠ y in 𝓝 x, f y = f x :=
    ((isOpen_discrete ({f x} : Set ℤ)).preimage f.continuous).mem_nhds (show x ∈ _ from rfl)
  have steps : ∀ᶠ y in 𝓝 x, ∀ i j, Step φ I A x i j → Step φ I A y i j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    let g := (φ (FreeGroup.of j))⁻¹
    filter_upwards [localEq (pull g I),localEq (pull g (A (i+1))),localEq (A i)]
      with y hy he ha
    simp only [pull_apply,g] at hy he
    unfold Step
    rw [hy,he,ha]
    exact id
  filter_upwards [localEq I,steps] with y he hs
  intro act i
  obtain ⟨s,card,hj⟩ := hx (he.symm.trans act) i
  exact ⟨s,card,fun j hj' => hs _ _ (hj j hj')⟩

variable [CompactSpace W] [T2Space W] [TotallyDisconnectedSpace W]
  {B : SubMulAction Γ W} (S : ℕ → SubMulAction Γ W)
  (cl : ∀ n, IsClosed (S n : Set W)) (dec : ∀ n, (S (n+1) : Set W) ⊆ S n)
  (lim : (B : Set W) = ⋂ n, (S n : Set W))

include cl dec lim in
omit [T2Space W] [TotallyDisconnectedSpace W] [ContinuousConstSMul Γ W] in
theorem holds_on_stage {U : Set W} (op : IsOpen U) (sub : (B : Set W) ⊆ U) :
    ∃ n, (S n : Set W) ⊆ U := by
  by_contra! hn
  have ne (n) : ((S n : Set W) ∩ Uᶜ).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (hn n)
    exact ⟨x,hx,hx'⟩
  obtain ⟨x,hx⟩ := exterior_point (fun n => (S n : Set W) ∩ Uᶜ)
    (fun n => (cl n).inter op.isClosed_compl) (fun n => inter_subset_inter (dec n) subset_rfl) ne
  exact (hx 0).2 (sub (by rw [lim]; exact mem_iInter.mpr fun n => (hx n).1))

include cl dec lim in
/-- §10.3. All active components and layers have one common coefficient. -/
theorem constant_on_base (change : ∀ n, Base.FiniteChanges Γ (S n))
    (hm : m = 2*h+5) (inj : Function.Injective φ)
    (I : C(B,ℤ)) (A : ZMod k → C(B,ℤ)) (ok : ∀ x, Many φ I A h x) :
    ∃ a : ℤ, ∀ x, I x = 1 → ∀ i, A i x = a := by
  have cB : IsClosed (B : Set W) := by rw [lim]; exact isClosed_iInter cl
  obtain ⟨J,rfl⟩ := extend_int cB I
  choose E e using fun i => extend_int cB (A i)
  have eq : A = fun i => res B (E i) := funext fun i => (e i).symm
  rw [eq] at ok ⊢
  obtain ⟨n,hn⟩ := holds_on_stage S cl dec lim (open_many φ J E h)
    (fun x hx => ok ⟨x,hx⟩)
  obtain ⟨a,ha⟩ := all_layers φ (res (S n) J) (fun i => res (S n) (E i))
    hm inj (fun x => hn x.property) (change n)
  have sub : (B : Set W) ⊆ (S n : Set W) := by rw [lim]; exact iInter_subset _ _
  exact ⟨a,fun x hx i => ha ⟨x.val,sub x.property⟩ hx i⟩

end Paper6.Ray
