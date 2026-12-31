import RandomFinitePartitions.Reports

/-! # §2.2. A simultaneous coupling of any finite family of reports -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling

open Fixed ProbabilityTheory

def loss (p q : Report) :=
  phi (2 * (1 - (∑' c, min (p.w c) (q.w c))))

abbrev Draw := ∀ p : Report, ↥p.active

def verdict (p q : Report) : Set Draw := {x | (x p).val ≠ (x q).val}

def identifier (W : Finset Ticket) (x : Ticket) : Fin (W.card+1) :=
  if h : x ∈ W then (W.equivFin ⟨x,h⟩).succ else 0

theorem faithful (W : Finset Ticket) : InjOn (identifier W) W := by
  intro x hx y hy e
  change x ∈ W at hx
  change y ∈ W at hy
  rw [identifier,identifier,dite_eq_left hx,dite_eq_left hy] at e
  exact congrArg Subtype.val (W.equivFin.injective (Fin.succ_injective _ e))

theorem finite_orders (F : Finset Report) :
    ∃ (n : ℕ) (d : Orders n → Draw), ∀ p ∈ F, ∀ q ∈ F,
      (uniformOn univ).real (d ⁻¹' verdict p q) ≤ loss p q := by
  let N := ∏ p ∈ F, p.den
  have e : 0 < N := Finset.prod_pos fun p _ => p.pos
  have dvd (p) (hp : p ∈ F) : p.den ∣ N := Finset.dvd_prod_of_mem Report.den hp
  let T (p : Report) := p.tickets N
  let W := F.biUnion T
  let f := identifier W
  let U (p) := (T p).image f
  have sub (p) (hp : p ∈ F) : T p ⊆ W := fun _ v => Finset.mem_biUnion.mpr ⟨_,hp,v⟩
  have size (p) (hp : p ∈ F) : (U p).card = N :=
    (Finset.card_image_iff.mpr ((faithful W).mono (sub p hp))).trans (p.card (dvd p hp))
  have pick (σ : Orders (W.card+1)) (p : Report) : ∃ c : ↥p.active,
      p ∈ F → ∃ t ∈ T p, σ ∈ wins (U p) (f t) ∧ t.1 = c.val := by
    by_cases h : p ∈ F
    · have u : (U p).Nonempty := Finset.card_pos.mp (by rw [size p h]; exact e)
      obtain ⟨i,m⟩ := winner _ u σ
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp m.1
      exact ⟨⟨t.1,(Finset.mem_sigma.mp ht).1⟩,fun _ => ⟨t,ht,m,rfl⟩⟩
    obtain ⟨c,hc⟩ := p.nonempty
    exact ⟨⟨c,hc⟩,fun a => (h a).elim⟩
  choose d hd using pick
  refine ⟨W.card+1,d,?_⟩
  intro p hp q hq
  have inj : InjOn f (↑(T p) ∪ ↑(T q)) :=
    (faithful W).mono (union_subset (sub p hp) (sub q hq))
  have eq : (different (U p) (U q)).card = ((T p ∪ T q) \ (T p ∩ T q)).card := by
    have union : (U p ∪ U q).card = (T p ∪ T q).card := by
      unfold U
      rw [← Finset.image_union,Finset.card_image_iff,Finset.coe_union]
      exact inj
    have inter : (U p ∩ U q).card = (T p ∩ T q).card := by
      unfold U
      rw [← Finset.image_inter_of_injOn _ _ inj,Finset.card_image_iff]
      intro x hx y hy g
      exact inj (Or.inl (Finset.mem_inter.mp hx).1) (Or.inl (Finset.mem_inter.mp hy).1) g
    have counts {α : Type} [DecidableEq α] (A B : Finset α) :
        ((A ∪ B) \ (A ∩ B)).card + (A ∩ B).card = (A ∪ B).card := by
      have s : A ∩ B ⊆ A ∪ B := fun i h => Finset.mem_union_left _ (Finset.mem_inter.mp h).1
      simpa only [Finset.inter_eq_right.mpr s] using
        Finset.card_sdiff_add_card_inter (A ∪ B) (A ∩ B)
    have a := counts (U p) (U q)
    rw [union,inter] at a
    exact Nat.add_right_cancel (a.trans (counts _ _).symm)
  have bad (σ) (no : σ ∈ d ⁻¹' verdict p q) :
      ∃ i ∈ different (U p) (U q), σ ∈ wins (U p ∪ U q) i := by
    have non : (U p ∪ U q).Nonempty :=
      (Finset.card_pos.mp (show 0 < (U p).card by rw [size p hp]; exact e)).mono
        Finset.subset_union_left
    obtain ⟨i,m⟩ := winner _ non σ
    refine ⟨i,Finset.mem_sdiff.mpr ⟨m.1,?_⟩,m⟩
    intro both
    obtain ⟨a,b⟩ := Finset.mem_inter.mp both
    obtain ⟨s,hs,u,v⟩ := hd σ p hp
    obtain ⟨t,ht,w,z⟩ := hd σ q hq
    have l : f s = i := unique u ⟨a,fun j h => m.2 j (Finset.mem_union_left _ h)⟩
    have k : f t = i := unique w ⟨b,fun j h => m.2 j (Finset.mem_union_right _ h)⟩
    have id : s = t := faithful W (sub p hp hs) (sub q hq ht) (l.trans k.symm)
    exact no (v.symm.trans ((congrArg Sigma.fst id).trans z))
  refine (bad_bound (fun _ v => (Finset.mem_sdiff.mp v).1) bad).trans ?_
  change ((different (U p) (U q)).card : ℝ) / (U p ∪ U q).card ≤ _
  rw [ratio e (size p hp) (size q hq),eq]
  exact (congrArg phi (p.delta q (dvd _ hp) (dvd _ hq) e)).le

end RandomFinitePartitions.Coupling
