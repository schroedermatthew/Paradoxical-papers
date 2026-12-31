import Paper9.LampInterval

/-! §11, Question 2. Verify the two strips and lift the cover
through the lamp kernel. -/
open Set Paper8
open scoped Pointwise Classical
noncomputable section
namespace Paper9.LampInterval
open Bits Dim
local instance : DecidableEq L := fun a b => Classical.propDecidable (a = b)

def thin (r d : ℕ) (x : L) := x.right.toAdd.natAbs ≤ d ∧ inside (r+d) x

lemma spread {r d : ℕ} {C S : Finset L}
    (h : ∀ g ∈ C, g.right.toAdd.natAbs ≤ d)
    (a : ∀ g ∈ C, inside r g) (b : ∀ g ∈ S, g.right = 1 ∧ inside r g)
    {x : L} (hx : x ∈ (box r)⁻¹*C*S*box r) : thin r d x := by
  obtain ⟨l,hl,m,hm,rfl⟩ := Finset.mem_mul.mp hx
  obtain ⟨q,hq,s,hs,rfl⟩ := Finset.mem_mul.mp hl
  obtain ⟨p,hp,c,hc,rfl⟩ := Finset.mem_mul.mp hq
  obtain ⟨y,hy,rfl⟩ := Finset.mem_inv.mp hp
  have pp := inv_box hy
  obtain ⟨ep,lp⟩ := (mem_box _ _).mp pp
  obtain ⟨em,lm⟩ := (mem_box _ _).mp hm
  obtain ⟨es,ls⟩ := b s hs
  have dc := h c hc
  refine ⟨by simpa only [SemidirectProduct.mul_right,ep,em,es,one_mul,mul_one] using dc,?_⟩
  intro i hi
  have hr : r < i.toAdd.natAbs := by omega
  have hs' : r < (c.right⁻¹*i).toAdd.natAbs := by
    change r < (-c.right.toAdd+i.toAdd).natAbs
    omega
  simp only [prod_at,SemidirectProduct.mul_right,ep,es,one_mul,mul_one,inv_one]
  rw [lp i hr,a c hc i hr,ls _ hs',lm _ hs']
  simp

abbrev Record (d : ℕ) := strip d × (strip d → K) × (strip d → K)

def record (r d : ℕ) (x : L) (h : thin r d x) : Record d :=
  (⟨x.right.toAdd,by
    have := h.1
    change -(d : ℤ) ≤ x.right.toAdd ∧ x.right.toAdd ≤ (d : ℤ)
    omega⟩,
   fun j => x.left.val (Multiplicative.ofAdd ((r:ℤ)+j.val)),
   fun j => x.left.val (Multiplicative.ofAdd (-(r:ℤ)+j.val)))

lemma same {r d : ℕ} {x y : L} (hx : thin r d x) (hy : thin r d y)
    (e : record r d x hx = record r d y hy) : x*y⁻¹ ∈ box r := by
  obtain ⟨m,t⟩ := Prod.mk.inj e
  obtain ⟨p,q⟩ := Prod.mk.inj t
  have eq : x.right = y.right := congrArg Multiplicative.ofAdd (congrArg Subtype.val m)
  refine cancel eq fun i hi => ?_
  by_cases h : r+d < i.toAdd.natAbs
  · exact (hx.2 i h).trans (hy.2 i h).symm
  by_cases s : 0 ≤ i.toAdd
  · let j : strip d := ⟨i.toAdd-r,by
      change -(d : ℤ) ≤ i.toAdd-r ∧ i.toAdd-r ≤ (d : ℤ)
      omega⟩
    have t : (r:ℤ)+j.val = i.toAdd := by dsimp [j]; omega
    have a := congrFun p j
    rwa [t] at a
  let j : strip d := ⟨i.toAdd+r,by
    change -(d : ℤ) ≤ i.toAdd+r ∧ i.toAdd+r ≤ (d : ℤ)
    omega⟩
  have t : -(r:ℤ)+j.val = i.toAdd := by dsimp [j]; omega
  have a := congrFun q j
  rwa [t] at a

theorem lamp_boxes (C : Finset L) :
    ∃ k : ℕ, ∀ S : Finset L, (∀ s ∈ S, s ∈ N) →
      ∃ B : Finset L, 1 ∈ B ∧ (∀ b ∈ B, b ∈ N) ∧ (∀ b ∈ B, b⁻¹ ∈ B) ∧
        Packed ⊥ B (B⁻¹*C*S*B) k := by
  obtain ⟨d,h⟩ := (C.finite_toSet.image fun c => c.right.toAdd.natAbs).bddAbove
  let e := Fintype.equivFin (Option (Record d))
  refine ⟨Fintype.card (Option (Record d)),fun S hs => ?_⟩
  obtain ⟨r,a⟩ := radius (C ∪ S)
  have bd {x} (hx : x ∈ (box r)⁻¹*C*S*box r) : thin r d x :=
    spread (fun c hc => h (mem_image_of_mem _ hc))
      (fun c hc => a c (Finset.mem_union_left _ hc))
      (fun s ts => ⟨hs s ts,a s (Finset.mem_union_right _ ts)⟩) hx
  let f (x : L) := e (if m : thin r d x then some (record r d x m) else none)
  refine ⟨box r,(mem_box _ _).mpr ⟨rfl,fun _ _ => rfl⟩,
    fun b hb => ((mem_box _ _).mp hb).1,fun _ hb => inv_box hb,f,?_⟩
  intro x hx y hy eq
  have he := e.injective eq
  rw [dite_eq_left (bd hx),dite_eq_left (bd hy)] at he
  exact ⟨_,same (bd hx) (bd hy) (Option.some.inj he),rfl⟩

end Paper9.LampInterval
