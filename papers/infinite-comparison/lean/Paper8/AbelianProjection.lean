import Paper8.AbelianBound

/-! §6.1. The integral boxes now lie in a fixed operator space. They
are evaluated at a variable element. This evaluation can have a large
kernel, so we transfer coverings rather than ratios of cardinalities. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8.Abelian

variable {A ι κ V : Type} [AddCommGroup A] [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℚ V]

def Hit (p : A →+ V) (e : (κ → ℚ) →ₗ[ℚ] V) (R : ℤ) (a : A) : Prop :=
  ∃ x, Box R x ∧ p a = e x

theorem projected_lifts (p : A →+ V) (e : (κ → ℚ) →ₗ[ℚ] V) {R : ℤ} (hr : 0 < R) :
    ∃ D : Finset A, D.Nonempty ∧ -D = D ∧
      (∀ v ∈ D, Hit p e R v) ∧ ∀ a, Hit p e R a → ∃ v ∈ D, p a = p v := by
  let E := e '' {x | Box R x} ∩ Set.range p
  have he : E.Finite := ((finite_box R).image e).subset (fun _ hy => hy.1)
  let : Finite E := he.to_subtype
  choose g hg using fun y : E => y.property.2
  let M := (Set.finite_range g).toFinset
  have good (v : A) (h : v ∈ M) : Hit p e R v := by
    obtain ⟨y,rfl⟩ := (Set.finite_range g).mem_toFinset.mp h
    obtain ⟨x,hx,hy⟩ := y.property.1
    exact ⟨x,hx,(hg y).trans hy.symm⟩
  have hit (a : A) (ha : Hit p e R a) : ∃ v ∈ M, p a = p v := by
    obtain ⟨x,hx,he'⟩ := ha
    let y : E := ⟨p a,⟨x,hx,he'.symm⟩,Set.mem_range_self a⟩
    exact ⟨g y,(Set.finite_range g).mem_toFinset.mpr (Set.mem_range_self y),(hg y).symm⟩
  refine ⟨M ∪ -M,?_,?_,?_,?_⟩
  · obtain ⟨a,ha,_⟩ := hit 0 ⟨0,fun _ => ⟨0,by simp,by simpa using hr.le⟩,by simp⟩
    exact ⟨a,mem_union_left _ ha⟩
  · ext x
    simp [or_comm]
  · intro v hv
    rcases mem_union.mp hv with h|h
    · exact good v h
    obtain ⟨w,hw,rfl⟩ := mem_neg.mp h
    obtain ⟨x,hx,e'⟩ := good w hw
    exact ⟨-x,hx.neg,by rw [map_neg,map_neg,e']⟩
  · intro a ha
    obtain ⟨v,hv,e'⟩ := hit a ha
    exact ⟨v,mem_union_left _ hv,e'⟩

theorem projected_reps (p : A →+ V) (e : (κ → ℚ) →ₗ[ℚ] V)
    (tor : ∀ x, p x = 0 → IsOfFinAddOrder x) {D : Finset A}
    {d C R : ℤ} (hd : 0 < d) (hr : 0 < R)
    (hit : ∀ x : A, Hit p e R x → ∃ v ∈ D, p x = p v)
    (P : Finset A) (bound : ∀ a ∈ P, ∃ y, Box (C * (d*R)) ((d:ℚ) • y) ∧ p a = e y) :
    ∃ T : Finset A, T.card ≤ Fintype.card (Cell κ d C) ∧
      ∀ x ∈ P, ∃ r ∈ T, ∃ v ∈ D, IsOfFinAddOrder (x-r-v) := by
  choose y hb hy using fun a : P => bound _ a.property
  obtain ⟨code,close⟩ := cells y hd hr hb
  let key := Set.range code
  choose w hw using fun k : key => k.property
  let g (k : key) := (w k).val
  refine ⟨univ.image g,card_image_le.trans ?_,?_⟩
  · rw [card_univ]
    exact Fintype.card_le_of_injective (Subtype.val : key → Cell κ d C) Subtype.val_injective
  intro x hx
  let a : P := ⟨x,hx⟩
  let k : key := ⟨code a,Set.mem_range_self a⟩
  have he : Hit p e R (x - g k) :=
    ⟨_,close a (w k) (hw k).symm,by
      rw [map_sub,map_sub]
      exact congrArg₂ (· - ·) (hy a) (hy (w k))⟩
  obtain ⟨v,hv,eq⟩ := hit _ he
  exact ⟨g k,mem_image_of_mem _ (mem_univ k),v,hv,tor _ (by rw [map_sub,eq,sub_self])⟩

/-- One uniform constant works for all projections intertwining a
fixed family of rational maps with the automorphisms on the layer. -/
theorem projected_sumset (p : A →+ V)
    (tor : ∀ x, p x = 0 → IsOfFinAddOrder x)
    (α : ι → AddAut A) (ht : FiniteTorsionOrbits α)
    (L : ι → V →ₗ[ℚ] V) (act : ∀ i x, p (α i x) = L i (p x))
    (u : ι → (κ → ℚ) →ₗ[ℚ] (κ → ℚ)) :
    ∃ J : ℕ, 0 < J ∧ ∀ (e : (κ → ℚ) →ₗ[ℚ] V), (∀ i x, L i (e x) = e (u i x)) →
      ∀ Z : Finset A, (∀ z ∈ Z, p z ∈ Set.range e) →
      ∃ B : Finset A, B.Nonempty ∧ -B = B ∧ ∀ i, (Z - B + B.image (α i)).card ≤ J * B.card := by
  obtain ⟨d,C,hd,_,bound⟩ := uniform u
  let J := Fintype.card (Cell κ d C) + 1
  refine ⟨J,Nat.succ_pos _,fun e he Z hz => ?_⟩
  choose v hv using fun z : Z => hz z.val z.property
  obtain ⟨m,R,hm,hr,hbox⟩ := scale v univ
  let q : A →+ V := m • p
  have kernel (x) (h : q x = 0) : IsOfFinAddOrder x :=
    tor x ((smul_eq_zero.mp (show m • p x = 0 from h)).resolve_left hm)
  have action (i x) : q (α i x) = L i (q x) := by
    change m • p (α i x) = L i (m • p x)
    rw [act,map_smul]
  obtain ⟨D,hD,sym,good,hit⟩ := projected_lifts q e hr
  apply absorb ht hD sym J
  intro i
  have h (a : A) (ha : a ∈ Z - D + D.image (α i)) :
      ∃ y, Box (C * (d*R)) ((d:ℚ) • y) ∧ q a = e y := by
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_add.mp ha
    obtain ⟨z,hz',w,hw,rfl⟩ := mem_sub.mp hb
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hc
    obtain ⟨x,hx,ex⟩ := good w hw
    obtain ⟨y,hy,ey⟩ := good t ht'
    let r : Z := ⟨z,hz'⟩
    have eq : q z = e (m • v r) := by rw [map_smul,hv]; rfl
    refine ⟨_,bound i R hr _ _ _ (hbox r (mem_univ _)) hx hy,?_⟩
    rw [map_add,map_sub,action,ex,ey,he,eq,map_add,map_sub]
  obtain ⟨T,ht'',cov⟩ := projected_reps q e kernel hd hr hit _ h
  exact ⟨T,Nat.le_succ_of_le ht'',cov⟩

end Paper8.Abelian
