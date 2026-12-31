import Paper7.MarkDomain

/-! # Paper 7, §14.4. Extending a Borel partition to the full shift

On the nonfree set use the first basic table whose finite domain contains
the point. A monochromatic factor orbit that meets this set would have
a least table index. At a point with this index the next point of the
table has the same index, so either its color changes or a nonidentity
factor element has a fixed point.
-/

noncomputable section
open Function Set Classical Paper7.Layer
namespace Paper7.MarksGame
open Table
variable {I G H : Type} [Group G] [Group H] [Countable G] [Countable H] [Countable I]
  [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem extend_partition (e : ProductOf I H ≃* G) (p : free G → I) (hp : Measurable p) :
    ∃ q : (G → Cantor) → I, Measurable q ∧ (∀ x : free G, q x.val = p x) ∧
      ∀ i (x : G → Cantor), (∀ a : H, q (shift (factorMap e i a) x) = i) →
        (∀ a : H, a ≠ 1 → shift (factorMap e i a) x ≠ x) → x ∈ free G := by
  let j := factorMap e
  obtain ⟨t,ht⟩ := (show (univ : Set (Tests (G → Cantor) I)).Countable from countable_univ).exists_eq_range
    (univ_nonempty)
  let f := fun k => run (t k)
  let D := fun k x => x ∈ free G ∨ Domain j (f k) x
  have cover (x) : ∃ k, D k x := by
    by_cases hx : x ∈ free G
    · exact ⟨0,.inl hx⟩
    obtain ⟨d,s,fin,sub,m,u⟩ := of_not_free e x hx
    obtain ⟨v,hv⟩ := test_match d fin
    obtain ⟨k,rfl⟩ := (show v ∈ range t from ht ▸ mem_univ v)
    exact ⟨k,.inr ⟨s,fin,sub,m,fun z hz =>
      restrictColor j d hz (u z hz) hv Subset.rfl⟩⟩
  have mf (k) : Measurable (f k) := run_measurable (t k)
  have mg := (free_gδ G).measurableSet
  have mD (k) : MeasurableSet {x | D k x} :=
    mg.union (domain_measurable j (f k) (mf k))
  let rank := fun x => Nat.find (cover x)
  let r := fun x => f (rank x) x
  have mr : Measurable r := Measurable.find (p := D) mf mD cover
  let q := Function.extend Subtype.val p r
  have off (x : G → Cantor) (hx : x ∉ free G) : q x = f (rank x) x := by
    have h : ¬∃ a : free G, a.val = x := by rintro ⟨a,rfl⟩;exact hx a.property
    simp only [q,Function.extend,dite_eq_right h,r]
  refine ⟨q,(MeasurableEmbedding.subtypeVal mg).measurable_extend hp mr,
    fun x => Subtype.val_injective.extend_apply p r x,?_⟩
  intro i x cell freeAt
  by_contra hx
  let v := fun a => shift (j i a) x
  have bad (a) : v a ∉ free G := by
    intro h
    have u := shift_free (j i a)⁻¹ h
    unfold v at u
    rw [← shift_mul,inv_mul_cancel,shift_one] at u
    exact hx u
  have witness : ∃ k : ℕ, ∃ a : H, rank (v a) = k := ⟨_,1,rfl⟩
  obtain ⟨a,ha⟩ := Nat.find_spec witness
  have minr (b) : rank (v a) ≤ rank (v b) := ha.trans_le (Nat.find_min' witness ⟨b,rfl⟩)
  have col (b) : f (rank (v b)) (v b) = i := (off _ (bad b)).symm.trans (cell b)
  have dom : Domain j (f (rank (v a))) (v a) :=
    (Nat.find_spec (cover (v a))).resolve_left (bad a)
  obtain ⟨b,nb,db,c⟩ := follow_inside j _ _ dom
  rw [col a] at db c
  have eq : shift (j i b) (v a) = v (b*a) := by simp only [v,map_mul,shift_mul]
  rw [eq] at db c
  have same : rank (v a) = rank (v (b*a)) :=
    (minr _).antisymm (Nat.find_min' (cover _) (Or.inr db))
  rcases c with fixed|diff
  · apply freeAt (a⁻¹*b*a)
    · intro l
      exact nb (by simpa [mul_assoc] using congrArg (fun u => a*u*a⁻¹) l)
    change shift (j i _) _ = _
    rw [mul_assoc,map_mul,shift_mul]
    change shift _ (v (b*a)) = _
    rw [fixed]
    simp only [v,← shift_mul,← map_mul,inv_mul_cancel,map_one,shift_one]
  · exact diff (same.symm ▸ col (b*a))

end Paper7.MarksGame
