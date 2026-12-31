import Paper9.CutVacant
import Mathlib.Data.Finset.Prod

/-! §2.2. A finite fiber with t points and v vacancies. The same plan is used for all fibers with the same data. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} 

lemma place {α β : Type} [Nonempty β] {S : Finset α} {T : Finset β}
    (h : S.card ≤ T.card) : ∃ f : α → β, MapsTo f S T ∧ InjOn f S := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := S) (β := T)
    (by simpa only [Fintype.card_coe] using h)
  let f (x : α) : β := if hx : x ∈ S then (e ⟨x,hx⟩).val else Classical.arbitrary β
  refine ⟨f,fun x hx => ?_,?_⟩
  · change x ∈ S at hx
    simp only [f,dite_eq_left hx]
    exact (e _).property
  intro x hx y hy eq
  change x ∈ S at hx
  change y ∈ S at hy
  simp only [f,dite_eq_left hx,dite_eq_left hy] at eq
  exact congrArg Subtype.val (e.injective (Subtype.ext eq))

abbrev Width (n : ℕ) := 2*(n+1)-1

structure Plan (G : Type) (n : ℕ) where
  pool : Finset G
  pack : G × Fin (n+1) → G × Fin (n+1)
  send : G → G × Fin (Width n)

def Works (D : Finset G) (U : Finset (G × Fin (n+1))) (p : Plan G n) :=
  p.pool ⊆ D ∧
  MapsTo p.pack U ((↑(D \ p.pool) : Set G) ×ˢ (univ : Set (Fin (n+1)))) ∧ InjOn p.pack U ∧
  MapsTo p.send D ((↑p.pool : Set G) ×ˢ (univ : Set (Fin (Width n)))) ∧ InjOn p.send D

lemma counts (m t v u : ℕ) (hm : 0 < m) (ht : t ≤ v) (hv : m ≤ v)
    (h : v + u = t*m) :
    v/m ≤ t ∧ u ≤ (t-v/m)*m ∧ t ≤ (v/m)*(2*m-1) := by
  have lo := Nat.div_pos hv hm
  have mod := Nat.mod_lt v hm
  have eq := Nat.div_add_mod v m
  have hi : v / m ≤ t := by
    apply (Nat.mul_le_mul_left_iff hm).mp
    rw [Nat.mul_comm t] at h
    omega
  refine ⟨hi,?_,?_⟩
  · rw [Nat.sub_mul,Nat.mul_comm (v/m)]
    omega
  · have aux := Nat.mul_le_mul_left (m-1) lo
    rw [Nat.mul_comm (v/m),show 2*m-1=m+(m-1) by omega,Nat.add_mul]
    omega

omit [Group G] in
theorem layout [Nonempty G] (D : Finset G) (U : Finset (G × Fin (n+1)))
    (ht : D.card ≤ (D ×ˢ Finset.univ \ U).card)
    (hv : n+1 ≤ (D ×ˢ Finset.univ \ U).card)
    (sub : U ⊆ D ×ˢ Finset.univ) : ∃ p, Works D U p := by
  have size : (D ×ˢ Finset.univ \ U).card + U.card = D.card * (n+1) := by
    rw [Finset.card_sdiff_of_subset sub,Nat.sub_add_cancel (Finset.card_le_card sub),
      Finset.card_product,Finset.card_univ,Fintype.card_fin]
  obtain ⟨le,a,b⟩ := counts _ _ _ _ (Nat.succ_pos n) ht hv size
  obtain ⟨R,inc,num⟩ := Finset.exists_subset_card_eq le
  let : Nonempty (Fin (Width n)) := ⟨⟨0,by unfold Width; omega⟩⟩
  obtain ⟨k,kt,ki⟩ := place (S := U) (T := (D \ R) ×ˢ (Finset.univ : Finset (Fin (n+1)))) (by
    rw [Finset.card_product,Finset.card_sdiff_of_subset inc,num,Finset.card_univ,Fintype.card_fin]
    exact a)
  obtain ⟨p,pt',pi⟩ := place (S := D) (T := R ×ˢ (Finset.univ : Finset (Fin (Width n)))) (by
    rw [Finset.card_product,num,Finset.card_univ,Fintype.card_fin]
    exact b)
  refine ⟨⟨R,k,p⟩,inc,?_,ki,?_,pi⟩
  · exact fun _ h => ⟨(Finset.mem_product.mp (kt h)).1,trivial⟩
  exact fun _ h => ⟨(Finset.mem_product.mp (pt' h)).1,trivial⟩

end Paper9.Cut
