import FiniteSeries.Partition
import FiniteSeries.Exhaustion

/-! # §§3.3–4. Packing in the quotient and the hyperfiniteness conclusion -/

noncomputable section
namespace FiniteSeries
open Set Filter
open scoped Classical

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Balls
variable {Q : Type} [Group Q] {D : Balls G} {π : G →* Q} {j : ℕ}
    (N : D.Net π (2*j) X)

/-- If the two right translates intersect then the chosen points are in a common H-orbit. -/
theorem Net.collision_of_intersection {v v' : G} (a : v ∈ D.B (2*j+2*j))
    (b : v' ∈ D.B (2*j+2*j)) {x : X} (va : N.V (v • x)) (vb : N.V (v' • x))
    {w w' : G} (hw : w ∈ D.B j) (hw' : w' ∈ D.B j) (eq : π w * π v = π w' * π v') :
    ∃ h : N.H, h.val • v' • x = v • x := by
  let u := w⁻¹*w'
  let z := v*v'⁻¹*u⁻¹
  have hu : u ∈ D.B (2*j) := D.mono (by omega : j+j ≤ 2*j) (D.mul (D.inv hw) hw')
  have hz : z ∈ D.B (5*(2*j)) :=
    D.mono (by omega : 2*j+2*j+(2*j+2*j)+2*j ≤ 5*(2*j)) (D.mul (D.mul a (D.inv b)) (D.inv hu))
  have e : π v = π u * π v' := by
    apply mul_left_cancel (a := π w)
    rw [eq]
    simp [u,← mul_assoc]
  have ker : π z = 1 := by simp [z,e, mul_assoc]
  obtain ⟨mem,inv⟩ := N.keep z hz ker
  have same : z • u • v' • x = v • x := by
    rw [← mul_smul,← mul_smul,show z*u*v' = v by unfold z;group]
  obtain ⟨h,hh,he⟩ := N.collision u hu (v' • x) vb ((inv _).mp (same.symm ▸ va))
  exact ⟨⟨z*h,N.H.mul_mem mem hh⟩,by change (z*h) • _ = _;rw [mul_smul,he,same]⟩

variable [MeasurableEq X] [MeasurableConstSMul G X]

/-- Count all the cells meeting a ball at once. Different words reaching the
same point cannot create extra cells. -/
theorem Net.pack {p : X → X} (hp : Measurable p) (near : ∀ x, D.Near (2*j) x (p x))
    (sel : ∀ x, N.V (p x)) (x : X) :
    (D.cells (N.partition hp) (2*j) x).card * (D.qball π j).card ≤
      (D.qball π (5*j)).card := by
  let R := N.partition hp
  let A := D.cells R (2*j) x
  let T := D.qball π j
  let U := D.qball π (5*j)
  have repr (c : ↥A) : ∃ y : X, Quotient.mk R.toSetoid y = c.val ∧
      ∃ v ∈ D.B (2*j+2*j), v • x = p y := by
    obtain ⟨t,ht,e⟩ := Finset.mem_image.mp c.prop
    obtain ⟨v,hv,h⟩ := near (t • x)
    exact ⟨_,e,v*t,D.mul hv ht,(mul_smul v t x).trans h⟩
  choose y hy v hv he using repr
  have sel' (c : ↥A) : N.V (v c • x) := (he c).symm ▸ sel _
  have hit (c : ↥A) (q : ↥T) : q.val * π (v c) ∈ U := by
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp q.prop
    exact Finset.mem_image.mpr ⟨w*v c,D.mono (by omega : j+(2*j+2*j) ≤ 5*j) (D.mul hw (hv _)),
      by rw [map_mul,e]⟩
  let f (z : ↥A × ↥T) : ↥U := ⟨_,hit z.1 z.2⟩
  have inj : Function.Injective f := by
    rintro ⟨c,q⟩ ⟨d,r⟩ h
    have e : q.val * π (v c) = r.val * π (v d) := congrArg Subtype.val h
    have eq : c = d := by
      obtain ⟨w,hw,ew⟩ := Finset.mem_image.mp q.prop
      obtain ⟨w',hw',ew'⟩ := Finset.mem_image.mp r.prop
      rw [← ew, ← ew'] at e
      obtain ⟨a,ha⟩ := N.collision_of_intersection (hv c) (hv d) (sel' c) (sel' d) hw hw' e
      apply Subtype.ext
      rw [← hy,← hy]
      rw [he,he] at ha
      exact (Quotient.sound (s := R.toSetoid) (a := y d) (b := y c) ⟨a,ha⟩).symm
    subst d
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel e))
  have card := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_prod,Fintype.card_coe] at card
  exact card

/-- Theorem 2, partition conclusion from the last instance of Lemma 3.
The input bound on the number of colors only needs to be independent of K. -/
theorem partition_of_uniform {b : ℕ} (loc : D.Local π) (u : D.Uniform π X)
    (poly : D.Polynomial π b) : D.Overlap X (5^(b+1)) := by
  intro r
  obtain ⟨j,l,doub⟩ := D.doubling π poly r
  obtain ⟨N⟩ := D.net π (2*j) loc u
  obtain ⟨p,hp,near,sel⟩ := N.select
  obtain ⟨d,bd⟩ := N.bounded hp near
  refine ⟨N.partition hp,d,bd,fun x => ?_⟩
  apply le_trans (Finset.card_le_card (D.cells_mono _ x l))
  exact Nat.le_of_mul_le_mul_right ((N.pack hp near sel x).trans doub) (D.qpos π j)

end Balls

/-- The hyperfinite conclusion for countably many stages. The degree of
quotient growth and the overlap are allowed to depend on the stage. -/
theorem hyperfinite_of_uniform {Q : Type} [Group Q] (S : Sequence G) (π : G →* Q)
    [MeasurableEq X] [MeasurableConstSMul G X] (b : ℕ → ℕ)
    (loc : ∀ n, (S.D n).Local π) (u : ∀ n, (S.D n).Uniform π X)
    (poly : ∀ n, (S.D n).Polynomial π (b n)) : Hyperfinite G X :=
  S.hyperfinite (fun n => 5^(b n+1))
    (fun n => Balls.partition_of_uniform (loc n) (u n) (poly n))

end FiniteSeries
