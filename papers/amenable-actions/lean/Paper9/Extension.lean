import Paper9.PrimaryDefs

/-! §5.3. Condition (I) for a central extension with torsion quotient.
Work over one quotient label at a time and retain finitely many lifts
modulo the intersection with the central kernel. -/

open Set
namespace Paper9

variable {G Q : Type} [Group G] [Group Q]

private theorem lift_options (f : G →* Q) (cen : f.ker ≤ Subgroup.center G)
    (ha : ConditionI f.ker) (H : Subgroup G) (q : Q) (ht : IsOfFinOrder q) :
    ∃ D : Set G, D.Finite ∧ ∀ x : G, f x = q → x ^ orderOf q ∈ H →
      ∃ y ∈ D, x⁻¹ * y ∈ H := by
  classical
  by_cases he : ∃ t : G, f t = q ∧ t ^ orderOf q ∈ H
  swap
  · exact ⟨∅,finite_empty,fun x hx hx' => (he ⟨x,hx,hx'⟩).elim⟩
  obtain ⟨t,het,hht⟩ := he
  let B := H.subgroupOf f.ker
  let : B.Normal := Subgroup.normal_of_le_center (by
    intro a _
    rw [Subgroup.mem_center_iff]
    exact fun b => Subtype.ext (Subgroup.mem_center_iff.mp (cen a.property) b.val))
  let p := QuotientGroup.mk' B
  have hi := ha.of_surjective p (QuotientGroup.mk'_surjective B)
  let v (w : f.ker ⧸ B) := t * w.out.val
  refine ⟨_,(hi.finite_pow ht.orderOf_pos).image v,?_⟩
  intro x hx hx'
  let a : f.ker := ⟨t⁻¹ * x,by simp [MonoidHom.mem_ker,hx,het]⟩
  have eq : t * a.val = x := mul_inv_cancel_left _ _
  have comm : Commute t a.val := Subgroup.mem_center_iff.mp (cen a.property) _
  have ha' : a ^ orderOf q ∈ B := by
    change ((a ^ orderOf q : f.ker) : G) ∈ H
    rw [Subgroup.coe_pow, ← H.mul_mem_cancel_left hht, ← comm.mul_pow, eq]
    exact hx'
  have hp : p a ^ orderOf q = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ha'
  refine ⟨v (p a),⟨p a,hp,rfl⟩,?_⟩
  have he' : a⁻¹ * (p a).out ∈ B := QuotientGroup.eq.mp (QuotientGroup.out_eq' (p a)).symm
  change x⁻¹ * (t * (p a).out.val) ∈ H
  rw [← eq,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  exact he'

theorem ConditionI.extension (f : G →* Q) (_hf : Function.Surjective f)
    (cen : f.ker ≤ Subgroup.center G) (ha : ConditionI f.ker) (hq : ConditionI Q)
    (ht : ∀ q : Q, IsOfFinOrder q) : ConditionI G := by
  classical
  intro H
  obtain ⟨D,avoid,hit⟩ := ha (H.subgroupOf f.ker)
  obtain ⟨E,avoid',hit'⟩ := hq (H.map f)
  choose T hT lift using fun q => lift_options f cen ha H q (ht q)
  let S := (Subtype.val '' (↑D : Set f.ker)) ∪ (⋃ q ∈ E, T q)
  have fs : S.Finite := (D.finite_toSet.image Subtype.val).union
    (E.finite_toSet.biUnion (fun q _ => hT q))
  have fin : (S \ (↑H : Set G)).Finite := fs.sdiff
  refine ⟨fin.toFinset,fun d hd => (fin.mem_toFinset.mp hd).2,fun L e => ?_⟩
  have le : H.subgroupOf f.ker ≤ L.subgroupOf f.ker := fun _ hx => e.le hx
  rcases le.eq_or_lt with eq|lt
  · have back (x : G) (hx : x ∈ L) (hk : f x = 1) : x ∈ H := by
      change (⟨x,hk⟩ : f.ker) ∈ H.subgroupOf f.ker
      rw [eq]
      exact hx
    have mlt : H.map f < L.map f := by
      refine lt_of_le_of_ne (Subgroup.map_mono e.le) (fun he => e.not_ge ?_)
      intro x hx
      obtain ⟨y,hy,ey⟩ := (show f x ∈ H.map f by
        rw [he]; exact Subgroup.mem_map_of_mem _ hx)
      have ht' := back (y⁻¹*x) (L.mul_mem (L.inv_mem (e.le hy)) hx) (by simp [ey])
      simpa using H.mul_mem hy ht'
    obtain ⟨q,hq',x,hx,ex⟩ := hit' _ mlt
    have hp := back (x ^ orderOf q) (L.pow_mem hx _) (by rw [map_pow,ex,pow_orderOf_eq_one])
    obtain ⟨y,hy,hy'⟩ := lift q x ex hp
    refine ⟨y,fin.mem_toFinset.mpr ⟨Or.inr (mem_iUnion₂.mpr ⟨q,hq',hy⟩),?_⟩,?_⟩
    · intro hyH
      have hxH : x ∈ H := by simpa using H.mul_mem hyH (H.inv_mem hy')
      exact avoid' q hq' ⟨x,hxH,ex⟩
    · simpa using L.mul_mem hx (e.le hy')
  · obtain ⟨d,hd,he⟩ := hit _ lt
    exact ⟨d.val,fin.mem_toFinset.mpr ⟨Or.inl ⟨d,hd,rfl⟩,avoid d hd⟩,he⟩

end Paper9
