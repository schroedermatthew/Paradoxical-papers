import Paper7.OrderSites

/-! # Paper 7, §4.2. Greedy Borel coloring with finite neighbor lists

A list may contain repetitions and the vertex itself. The degree
bound counts distinct other vertices. -/

noncomputable section
open Set Function Classical Paper7.Pairing Paper7.Ordering
namespace Paper7.Greedy
variable {X I : Type} [MeasurableSpace X] [StandardBorelSpace X] [Fintype I]
    (v : I → X → X)

theorem stages (mv : ∀ i, Measurable (v i)) :
    ∃ t : X → ℕ, Measurable t ∧ ∀ x i, v i x ≠ x → t x ≠ t (v i x) := by
  obtain ⟨c,hc,ci⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let B := Σ n : ℕ, Fin n → Bool
  let : Nonempty B := ⟨⟨0,fun _ => false⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat B
  let U (b : B) : Set X := {x | ∀ j : Fin b.1, c x j.val = b.2 j}
  have mu (b) : MeasurableSet (U b) := by
    rw [show U b = ⋂ j : Fin b.1, {x | c x j.val = b.2 j} by ext; simp [U]]
    exact MeasurableSet.iInter fun j =>
      ((measurable_pi_apply j.val).comp hc) (measurableSet_singleton _)
  let V (k : ℕ) := U (e k) ∩ ⋂ i, ({x | v i x = x} ∪ v i ⁻¹' (U (e k))ᶜ)
  have mb (k) : MeasurableSet (V k) := (mu _).inter (MeasurableSet.iInter fun i =>
    (measurableSet_eq_fun (mv i) measurable_id).union ((mu _).compl.preimage (mv i)))
  have hit (x : X) : ∃ k, x ∈ V k := by
    have pos (i) : ∃ m, v i x ≠ x → c (v i x) m ≠ c x m := by
      by_cases a : v i x = x
      · exact ⟨0,fun h => (h a).elim⟩
      obtain ⟨m,h⟩ := not_forall.mp (fun h => a (ci (funext h)))
      exact ⟨m,fun _ => h⟩
    choose m hm using pos
    let n := Finset.univ.sup m + 1
    obtain ⟨k,hk⟩ := he ⟨n,fun j => c x j.val⟩
    refine ⟨k,?_⟩
    unfold V
    rw [hk]
    refine ⟨fun _ => rfl,mem_iInter.mpr fun i => ?_⟩
    by_cases a : v i x = x
    · exact .inl a
    exact .inr (fun h => hm i a (h ⟨m i,Nat.lt_succ_of_le (Finset.le_sup
      (f := m) (Finset.mem_univ i))⟩))
  refine ⟨fun x => Nat.find (hit x),measurable_find hit mb,?_⟩
  intro x i hi e
  have a := (mem_iInter.mp (Nat.find_spec (hit x)).2 i).resolve_left hi
  have b := (Nat.find_spec (hit (v i x))).1
  dsimp only at e
  rw [← e] at b
  exact a b

def near (x : X) : Finset X := (Finset.univ.image fun i => v i x).erase x

theorem refresh {d : ℕ} (mv : ∀ i, Measurable (v i)) (ht : ∀ x, (near v x).card ≤ d)
    (u : X → Fin (d+1)) (hu : Measurable u) :
    ∃ a : X → Fin (d+1), Measurable a ∧ ∀ x i, v i x ≠ x → a x ≠ u (v i x) := by
  let P := fun (x : X) (z : Fin (d+1)) => ∀ i, v i x = x ∨ z ≠ u (v i x)
  have m (z) : MeasurableSet {x | P x z} := by
    rw [show {x | P x z} = ⋂ i, ({x | v i x = x} ∪ {x | z = u (v i x)}ᶜ) by
      ext; simp [P]]
    exact MeasurableSet.iInter fun i => (measurableSet_eq_fun (mv i) measurable_id).union
      (measurableSet_eq_fun measurable_const (hu.comp (mv i))).compl
  have h (x) : ∃ z, P x z := by
    have bound := Finset.card_image_le (s := near v x) (f := u)
    obtain ⟨z,hz⟩ : ∃ z, z ∉ (near v x).image u := by
      by_contra! he
      rw [Finset.eq_univ_of_forall he,Finset.card_univ,Fintype.card_fin] at bound
      have := ht x
      omega
    refine ⟨z,fun i => or_iff_not_imp_left.mpr fun ne e => hz ?_⟩
    exact Finset.mem_image.mpr ⟨_,Finset.mem_erase.mpr
      ⟨ne,Finset.mem_image_of_mem (fun j => v j x) (Finset.mem_univ i)⟩,e.symm⟩
  obtain ⟨a,ha,hh⟩ := finite_choice P m h
  exact ⟨a,measurable_switch ha (fun i _ => i) (fun _ => measurable_const),fun x i ne => (hh x i).resolve_left ne⟩
end Paper7.Greedy
