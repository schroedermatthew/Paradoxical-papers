import Paper9.ShiftDefs

/-! Section 5.2. Failure of the finite hitting condition at H gives
arbitrarily many right cosets. A double count in one finite subgroup
finds a fresh pair of cosets on which to change a configuration. -/

open Set
open scoped Classical
namespace Paper9.Shift

variable {G : Type} [Group G] {H : Subgroup G}

def Avoid (H : Subgroup G) : Prop :=
  ∀ A : Finset G, ∃ L : Subgroup G, H < L ∧ ∀ a ∈ A, a ∈ L → a ∈ H

lemma condition_of_no_avoid (h : ∀ H : Subgroup G, ¬ Avoid H) : ConditionI G := by
  intro H
  have hn := h H
  unfold Avoid at hn
  push Not at hn
  obtain ⟨A,hA⟩ := hn
  refine ⟨A.filter (· ∉ H),fun d hd => (Finset.mem_filter.mp hd).2,fun L hL => ?_⟩
  obtain ⟨a,ha,hl,hn⟩ := hA L hL
  exact ⟨a,Finset.mem_filter.mpr ⟨ha,hn⟩,hl⟩

lemma outside {L : Subgroup G} (h : H < L) : ∃ t ∈ L, t ∉ H := by
  by_contra! hn
  exact h.not_ge (fun t ht => hn t ht)

lemma fresh (h : Avoid H) (A : Finset G) : ∃ t, ∀ a ∈ A, t*a⁻¹ ∉ H := by
  obtain ⟨L,hL,ha⟩ := h A
  obtain ⟨t,ht,hn⟩ := outside hL
  refine ⟨t,fun a ham he => hn ?_⟩
  have hl : a ∈ L := by
    have := L.mul_mem (L.inv_mem (hL.le he)) ht
    simpa using this
  simpa using H.mul_mem he (ha a ham hl)

lemma many (h : Avoid H) (n : ℕ) :
    ∃ T : Finset G, T.card = n ∧ ∀ a ∈ T, ∀ b ∈ T, a*b⁻¹ ∈ H → a = b := by
  induction n with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨T,hn,hd⟩ := ih
    obtain ⟨t,ht⟩ := fresh h T
    have hnt : t ∉ T := fun he => ht t he (by simp)
    refine ⟨insert t T,by rw [Finset.card_insert_of_notMem hnt,hn],?_⟩
    intro a ha b hb he
    rcases Finset.mem_insert.mp ha with rfl|ha <;>
      rcases Finset.mem_insert.mp hb with e|hb
    · exact e.symm
    · exact False.elim (ht _ hb he)
    · subst b
      exact False.elim (ht _ ha (by simpa using H.inv_mem he))
    · exact hd _ ha _ hb he

omit [Group G] in
/-- An injective family covered by another finite family cannot be larger. -/
private lemma card_le_of_cover {I J : Type} [Fintype I] [Fintype J]
    (f : I → G) (b : J → G) (hi : Function.Injective f) (hc : ∀ i, ∃ j, b j = f i) :
    Fintype.card I ≤ Fintype.card J := by
  choose c he using hc
  exact Fintype.card_le_of_injective c fun i j hij =>
    hi ((he i).symm.trans ((congrArg b hij).trans (he j)))

/-- The elements t and g⁻¹t both avoid every right H-coset meeting A. -/
theorem fresh_pair (lf : LocallyFiniteGroup G) (h : Avoid H) (A : Finset G) (g : G) :
    ∃ t, (∀ a ∈ A, t*a⁻¹ ∉ H) ∧ (∀ a ∈ A, g⁻¹*t*a⁻¹ ∉ H) := by
  obtain ⟨T,hT,sep⟩ := many h (2*A.card+1)
  let S := insert g (A ∪ T)
  let F := Subgroup.closure (↑S : Set G)
  have hf : (F : Set G).Finite := lf S
  have hg : g ∈ F := Subgroup.subset_closure (Finset.mem_insert_self _ _)
  have ha (a : G) (e : a ∈ A) : a ∈ F := Subgroup.subset_closure
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ e))
  have ht (t : G) (e : t ∈ T) : t ∈ F := Subgroup.subset_closure
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ e))
  let K := F ⊓ H
  have hk : (K : Set G).Finite := hf.subset (fun _ u => u.1)
  let : Fintype K := hk.fintype
  let f (p : T × K) : G := (p.2 : G) * (p.1 : G)
  let b (p : Bool × A × K) : G :=
    if p.1 then g * (p.2.2 : G) * (p.2.1 : G) else (p.2.2 : G) * (p.2.1 : G)
  have inj : Function.Injective f := by
    rintro ⟨t,u⟩ ⟨s,v⟩ e
    change (u:G) * (t:G) = (v:G) * (s:G) at e
    have same : (t:G) * (s:G)⁻¹ ∈ H := by
      have val : (t:G) * (s:G)⁻¹ = (u:G)⁻¹ * (v:G) := by
        rw [eq_inv_mul_iff_mul_eq,← mul_assoc,e,mul_inv_cancel_right]
      rw [val]
      exact H.mul_mem (H.inv_mem u.property.2) v.property.2
    have he : t = s := Subtype.ext (sep t t.property s s.property same)
    subst s
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel e))
  by_contra hn
  have cover (i : T × K) : ∃ j, b j = f i := by
    let x := f i
    have hx : x ∈ F := F.mul_mem i.2.property.1 (ht _ i.1.property)
    by_cases he : ∃ a ∈ A, x*a⁻¹ ∈ H
    · obtain ⟨a,ham,he⟩ := he
      have hu : x*a⁻¹ ∈ K := ⟨F.mul_mem hx (F.inv_mem (ha _ ham)),he⟩
      exact ⟨(false,⟨a,ham⟩,⟨_,hu⟩),by simp [b,x]⟩
    push Not at he
    have he' : ∃ a ∈ A, g⁻¹*x*a⁻¹ ∈ H := by
      by_contra! hh
      exact hn ⟨x,he,hh⟩
    obtain ⟨a,ham,he'⟩ := he'
    have hu : g⁻¹*x*a⁻¹ ∈ K :=
      ⟨F.mul_mem (F.mul_mem (F.inv_mem hg) hx) (F.inv_mem (ha _ ham)),he'⟩
    exact ⟨(true,⟨a,ham⟩,⟨_,hu⟩),by simp [b,x,← mul_assoc]⟩
  have bound := card_le_of_cover f b inj cover
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,hT,← mul_assoc] at bound
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Fintype.card_pos (α := K))).not_ge bound

end Paper9.Shift
