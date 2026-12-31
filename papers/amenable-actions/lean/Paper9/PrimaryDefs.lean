import Mathlib.Data.ZMod.QuotientGroup
import Paper9.Isolation

/-! Section 5.3. Present a Prüfer group by compatible generators of
the cyclic subgroups of orders p, p², … . A finite sum is expressed as
the actual direct product over a finite index type, possibly empty. -/

open Set
namespace Paper9

def IsPruefer (P : Type) [CommGroup P] : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ u : ℕ → P,
    (∀ n, orderOf (u n) = p^(n+1)) ∧ (∀ n, (u (n+1))^p = u n) ∧
    ∀ x, ∃ n, x ∈ Subgroup.zpowers (u n)

def PrueferProduct (A : Type) [Group A] : Prop :=
  ∃ (I : Type) (_ : Finite I) (P : I → Type) (_ : ∀ i, CommGroup (P i)),
    (∀ i, IsPruefer (P i)) ∧ Nonempty ((∀ i, P i) ≃* A)

def CentralPruefer (G : Type) [Group G] : Prop :=
  ∃ A : Subgroup G, A ≤ Subgroup.center G ∧ A.FiniteIndex ∧ PrueferProduct A

variable {G Q : Type} [Group G] [Group Q]

theorem ConditionI.of_surjective (h : ConditionI G) (f : G →* Q)
    (hf : Function.Surjective f) : ConditionI Q := by
  classical
  intro H
  obtain ⟨D,avoid,hit⟩ := h (H.comap f)
  refine ⟨D.image f,?_,fun L e => ?_⟩
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    exact avoid x hx
  · have lt : H.comap f < L.comap f :=
      lt_of_le_of_ne (Subgroup.comap_mono e.le) (fun he => e.ne (Subgroup.comap_injective hf he))
    obtain ⟨d,hd,he⟩ := hit _ lt
    exact ⟨f d,Finset.mem_image_of_mem _ hd,he⟩

theorem ConditionI.of_injective (h : ConditionI G) (f : Q →* G)
    (hf : Function.Injective f) : ConditionI Q := by
  intro H
  obtain ⟨D,avoid,hit⟩ := h (H.map f)
  have fin := D.finite_toSet.preimage hf.injOn
  refine ⟨fin.toFinset,fun d hd he => avoid (f d) (fin.mem_toFinset.mp hd)
    (Subgroup.mem_map_of_mem f he),fun L e => ?_⟩
  have lt : H.map f < L.map f :=
    lt_of_le_of_ne (Subgroup.map_mono e.le) (fun he => e.ne (Subgroup.map_injective hf he))
  obtain ⟨_,hd,x,hx,rfl⟩ := hit _ lt
  exact ⟨x,fin.mem_toFinset.mpr hd,hx⟩

theorem ConditionI.finite_pow (h : ConditionI G) {n : ℕ} (hn : 0 < n) :
    {x : G | x ^ n = 1}.Finite := by
  apply ((h.bounded_subgroups n).biUnion (t := fun H : Subgroup G => (H : Set G))
    (fun _ hK => hK.1)).subset
  intro x hx
  have hf : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hx⟩
  have hc : (Subgroup.zpowers x : Set G).ncard = orderOf x := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_zpowers x
  have fin : (Subgroup.zpowers x : Set G).Finite := by
    by_contra he
    have hz := Set.Infinite.ncard he
    exact (orderOf_pos_iff.mpr hf).ne' (hc.symm.trans hz)
  exact mem_iUnion₂.mpr ⟨_,⟨fin,hc.le.trans (orderOf_le_of_pow_eq_one hn hx)⟩,
    Subgroup.mem_zpowers x⟩

lemma LocallyFiniteGroup.torsion (h : LocallyFiniteGroup G) (x : G) : IsOfFinOrder x := by
  have hf : (Subgroup.zpowers x : Set G).Finite := by
    simpa only [Subgroup.zpowers_eq_closure,Finset.coe_singleton] using h {x}
  let : Finite (Subgroup.zpowers x) := hf.to_subtype
  exact orderOf_pos_iff.mp (by rw [← Nat.card_zpowers]; exact Nat.card_pos)

end Paper9
