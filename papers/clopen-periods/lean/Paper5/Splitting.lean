import Paper5.Regular
import Paper5.Abelian

/-!
# Forgetting the order of the factors by taking coinvariants

For a bounded complex of regular modules which is exact above degree zero,
construct equivariant sections on cycles by descending induction.
This gives integral exactness on coinvariants even in the bottom positive
degree. No splitting of the image inside the degree-zero group is needed.
-/

noncomputable section
namespace Paper5.Regular

variable {P A B C : Type*} [Group P] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- On the boundaries the lift subtracting the retraction is canonical. -/
theorem extend [Module.Free ℤ A] [Module.Free ℤ C]
    (f : A →+ C) (d : B →+ A) (hfd : ∀ x, f (d x) = 0)
    (hex : ∀ x, f x = 0 → ∃ y, d y = x)
    (p : B →+ B) (hp : ∀ x, d x = 0 → p x = x) :
    ∃ b : A →+ B, ∀ x, b (d x) = x - p x := by
  obtain ⟨u,hu⟩ := section_image f
  let π := AddMonoidHom.id A - u.comp f.toIntLinearMap.rangeRestrict.toAddMonoidHom
  have hπ (x : A) : f (π x) = 0 := by
    change f (x - u (f.toIntLinearMap.rangeRestrict x)) = 0
    rw [map_sub,hu]
    exact sub_self _
  have hπd (x : B) : π (d x) = d x := by
    have h : f.toIntLinearMap.rangeRestrict (d x) = 0 := Subtype.ext (hfd x)
    change d x - u (f.toIntLinearMap.rangeRestrict (d x)) = d x
    rw [h,map_zero,sub_zero]
  obtain ⟨s,hs⟩ := section_image d
  let r : A →+ d.toIntLinearMap.range := {
    toFun x := ⟨π x,hex _ (hπ x)⟩
    map_zero' := Subtype.ext (map_zero π)
    map_add' x y := Subtype.ext (map_add π x y) }
  refine ⟨(AddMonoidHom.id B - p).comp (s.comp r),fun x => ?_⟩
  let y := s (r (d x))
  have hy : d y = d x := (hs _).trans (hπd x)
  have e := hp (y-x) (by rw [map_sub,hy,sub_self])
  rw [map_sub] at e
  change y - p y = x - p x
  exact (congrArg (fun z => z - p y) (sub_eq_iff_eq_add.mp e.symm)).trans (by abel)

def equivLift (b : (P → A) →+ (P → B)) : (P → A) →+ (P → B) where
  toFun x g := b (shift g⁻¹ x) 1
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem equivLift_eq (b : (P → A) →+ (P → B)) : equivariant (equivLift b) := by
  intro g x
  ext h
  change b (shift h⁻¹ (shift g x)) 1 = b (shift (g⁻¹*h)⁻¹ x) 1
  rw [← shift_mul,mul_inv_rev,inv_inv]

/-- One step down the complex. The retraction on the next term is
subtracted before taking the coefficient of the identity. -/
theorem lower [Module.Free ℤ (P → A)] [Module.Free ℤ (P → C)]
    (f : (P → A) →+ (P → C)) (d : (P → B) →+ (P → A))
    (hd : equivariant d) (hfd : ∀ x, f (d x) = 0)
    (hex : ∀ x, f x = 0 → ∃ y, d y = x)
    (p : (P → B) →+ (P → B)) (he : equivariant p)
    (hp : ∀ x, d x = 0 → p x = x) (hz : ∀ x, d (p x) = 0) :
    ∃ s : (P → A) →+ (P → B), equivariant s ∧ ∀ x, f x = 0 → d (s x) = x := by
  obtain ⟨b,hb⟩ := extend f d hfd hex p hp
  refine ⟨equivLift b, equivLift_eq b,fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := hex x hx
  have eq : equivLift b (d y) = y - p y := by
    ext g
    change b (shift g⁻¹ (d y)) 1 = _
    rw [← hd,hb,he]
    simp [shift_apply]
  rw [eq,map_sub,hz,sub_zero]

variable {Q : ℕ → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module.Free ℤ (P → Q i)]
  (d : ∀ i : ℕ, (P → Q (i+1)) →+ (P → Q i))
  (hd : ∀ i, equivariant (d i))
  (zero : ∀ i x, d i (d (i+1) x) = 0)
  (exactAt : ∀ i x, d i x = 0 → ∃ y, d (i+1) y = x)
  {n : ℕ} (top : ∀ x, d n x = 0 → x = 0)

include hd zero exactAt top in
theorem sections (i : ℕ) (hi : i ≤ n) :
    ∃ s : (P → Q (i+1)) →+ (P → Q (i+2)), equivariant s ∧
      ∀ x, d i x = 0 → d (i+1) (s x) = x := by
  induction hi using Nat.decreasingInduction with
  | self =>
    refine ⟨0,fun g x => by simp, fun x hx => by simp [top x hx]⟩
  | of_succ i _ ih =>
    obtain ⟨s,he,h⟩ := ih
    apply lower (d i) (d (i+1)) (hd _) (zero _) (exactAt _) ((d (i+2)).comp s) _ h
    · exact fun x => zero _ _
    · intro g x
      rw [AddMonoidHom.comp_apply,he,hd,AddMonoidHom.comp_apply]

include hd zero exactAt top in
/-- Exactness at every positive degree through the top after taking
coinvariants. In particular one may take i = 0 (exactness at Q₁). -/
theorem coinvariant_exact [Fintype P] (i : ℕ) (hi : i ≤ n) (x : P → Q (i+1))
    (hx : d i x ∈ rel P (Q i)) :
    ∃ y : P → Q (i+2), x - d (i+1) y ∈ rel P (Q (i+1)) := by
  obtain ⟨s,he,h⟩ := sections d hd zero exactAt top i hi
  have hc := (mem_rel _).mp hx
  rw [norm_comm (hd i)] at hc
  refine ⟨s x, (mem_rel _).mpr ?_⟩
  rw [map_sub,norm_comm (hd _),norm_comm he,h _ hc,sub_self]

end Paper5.Regular
