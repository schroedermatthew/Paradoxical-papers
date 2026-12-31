import Paper7.RecurrentDevelop

/-! # Paper 7 §5.1. Surjectivity at each new level

Instead of making choices separately on infinitely many new branches,
take a countable supply of copies of the old component and a target
component. Give each an auxiliary side. One fresh generator per side
pairs every source state with the root of a distinct target copy on
the other side. The free-group development is a decoration of the
Cayley tree and retains all earlier data in the root component.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Recurrent
variable {n j : ℕ} {r : Rule} {p : Plan}

def translate (z : Raw) (g : Γ) : Raw := fun a => z (g*a.1,a.2)

theorem Legal.translate {i : ℕ} {z : Raw} (h : Legal n i r z) (g : Γ) :
    Legal n i r (Recurrent.translate z g) := by
  refine ⟨fun _ => h.sizes _,fun _ => h.valid _,fun _ => h.sep _,?_,?_⟩
  · intro v a
    simp only [Recurrent.translate,← mul_assoc]
    exact h.linked _ a
  · intro v pos inc a ha
    simp only [Recurrent.translate,← mul_assoc]
    exact h.landing (g*v) pos inc a ha

namespace Copies

abbrev Place := Γ × Bool × ℕ
abbrev State := Place × Bool

def swap (f : Place → Place) (b : Bool) (x : State) : State :=
  if x.2 = b then (f x.1,!b)
  else if h : x.1 ∈ range f then (h.choose,b) else x

theorem forward (f : Place → Place) (b : Bool) (x : Place) :
    swap f b (x,b) = (f x,!b) := by simp [swap]

theorem back (f : Place → Place) (hi : Injective f) (b : Bool) (x : Place) :
    swap f b (f x,!b) = (x,b) := by
  have h : f x ∈ range f := mem_range_self _
  simp only [swap,ite_eq_right (show (!b) ≠ b by simp),dite_eq_left h]
  exact Prod.ext (hi h.choose_spec) rfl

theorem invol (f : Place → Place) (hi : Injective f) (b : Bool) : Involutive (swap f b) := by
  rintro ⟨x,s⟩
  by_cases he : s = b
  · subst s; rw [forward,back _ hi]
  by_cases hx : x ∈ range f
  · obtain ⟨y,rfl⟩ := hx
    have h : s = !b := by cases s <;> cases b <;> simp_all
    rw [h,back _ hi,forward]
  have e : swap f b (x,s) = (x,s) := by simp [swap,he,hx]
  rw [e,e]

def toggle (f : Place → Place) (hi : Injective f) (b : Bool) : Equiv.Perm State :=
  ⟨swap f b,swap f b,invol f hi b,invol f hi b⟩

def earlier (g : Γ) : Equiv.Perm State where
  toFun x := ((x.1.1*g⁻¹,x.1.2),x.2)
  invFun x := ((x.1.1*g,x.1.2),x.2)
  left_inv x := by simp
  right_inv x := by simp

def σ (r : Rule) (f : Place → Place) (hi : Injective f) (a : ℕ) : Equiv.Perm State :=
  if a < r.start then earlier (FreeGroup.of a)
  else toggle f hi (decide (r.start < a))

def slot (r : Rule) (b : Bool) : Slot := (r.start+b.toNat,true)

theorem toggle_slot (f : Place → Place) (hi : Injective f) (r : Rule) (b : Bool) (x : State) :
    visit (σ r f hi) x (edge (slot r b)) = swap f b x := by
  have e : σ r f hi (r.start+b.toNat) = toggle f hi b := by
    cases b <;> simp [σ]
  rw [slot,visit_true,e]
  rfl

def fresh (r : Rule) (f : Place → Place) (x : State) : Star :=
  ⟨{slot r x.2}, if x.1 ∈ range f then {slot r (!x.2)} else ∅, false⟩

theorem linked (f : Place → Place) (hi : Injective f) (r : Rule) (x : State) (a : Slot) :
    a ∈ (fresh r f x).out ↔ a ∈ (fresh r f (visit (σ r f hi) x (edge a))).inc := by
  obtain ⟨z,b⟩ := x
  constructor
  · intro h
    obtain rfl : a = slot r b := Finset.mem_singleton.mp h
    rw [toggle_slot,forward]
    simp [fresh]
  · let y := visit (σ r f hi) (z,b) (edge a)
    change a ∈ (fresh r f y).inc → _
    intro h
    have go : y = visit (σ r f hi) (z,b) (edge a) := rfl
    obtain ⟨w,c⟩ := y
    simp only [fresh] at h
    split at h
    · rename_i h'
      obtain ⟨v,rfl⟩ := h'
      obtain rfl : a = slot r (!c) := Finset.mem_singleton.mp h
      rw [toggle_slot] at go
      have eq := congrArg (swap f (!c)) go
      rw [invol f hi (!c) (z,b)] at eq
      have e : swap f (!c) (f v,c) = (v,!c) := by simpa using back f hi (!c) v
      rw [e] at eq
      have : (!c) = b := congrArg Prod.snd eq
      simp [fresh,this]
    · exact (Finset.notMem_empty _ h).elim

def old (z y : Raw) (x : State) := translate (if x.1.2.1 then y else z) x.1.1

theorem along (z y : Raw) (f : Place → Place) (hi : Injective f) (x : State)
    (a : Slot) (ha : a.1 < r.start) (v : Γ) (i : ℕ) :
    old z y (visit (σ r f hi) x (edge a)) (v,i) = old z y x (edge a * v,i) := by
  obtain ⟨a,b⟩ := a
  change a < r.start at ha
  cases b
  · rw [visit_false,σ,ite_eq_left ha]
    simp only [earlier,Equiv.coe_fn_mk,old,translate,edge,FreeGroup.mk_eq_inv_of,mul_assoc]
    rfl
  · rw [visit_true,σ,ite_eq_left ha]
    simp only [earlier,Equiv.coe_fn_symm_mk,old,translate,edge,FreeGroup.mk_eq_of,mul_assoc]
    rfl

theorem exists_extension (z : Raw) (pos : 0 < j) (hz : Through n p j z) (ht : Through n p j r.witness)
    (wide : 2 ≤ r.width) :
    ∃ (E : Extension State n j p r) (x : State), E.old x = z := by
  obtain ⟨k,hk⟩ := exists_injective_nat Place
  let f : Place → Place := fun x => (1,true,k x)
  have hi : Injective f := fun _ _ h => hk (congrArg (fun x : Place => x.2.2) h)
  have slots (b : Bool) : slot r b ∈ r.slots := by
    rw [Rule.mem_slots,slot,Rule.stop]
    have := Bool.toNat_le b
    simp only
    omega
  let E : Extension State n j p r := {
    σ := σ r f hi
    old := old z r.witness
    legal := fun x i h => by
      unfold old
      split
      · exact (ht i h).translate _
      · exact (hz i h).translate _
    along := along _ _ _ hi
    fresh := fresh r f
    sizes := fun x => by simp [counts,fresh,show j ≠ 0 from by omega]
    valid := fun x => by
      simp only [fits,fresh]
      split <;> simp [slots]
    sep := fun x a h => by
      obtain rfl := Finset.mem_singleton.mp h
      simp only [fresh]
      split <;> simp [rev,slot]
    linked := linked f hi r
    landing := fun x _ h => by
      simp only [fresh] at h
      split at h
      · rename_i hy
        obtain ⟨a,ha⟩ := hy
        intro p _
        simp [old,translate,← ha,f]
      · simp at h }
  refine ⟨E,((1,false,0),false),?_⟩
  funext ⟨v,i⟩
  simp [E,old,translate]

end Copies

theorem extend {z : Raw} (pos : 0 < j) (hz : Through n p j z)
    (prev : Previous j r.start p) (older : r.older j)
    (ht : Through n p j r.witness) (wide : 2 ≤ r.width) :
    ∃ y, Agrees j r.start y z ∧ Through n p j y ∧ Legal n j r y := by
  obtain ⟨E,x,hx⟩ := Copies.exists_extension z pos hz ht wide
  exact ⟨E.develop x,hx ▸ E.agrees x,E.older prev x,E.current older x⟩

end Paper7.Recurrent
