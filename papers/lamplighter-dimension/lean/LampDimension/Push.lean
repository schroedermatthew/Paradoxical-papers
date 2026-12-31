import LampDimension.Insertion

/-! Every word gives an injection of descriptions into the enlarged set. -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m h r s H : ℕ}

def Push (m h r s : ℕ) (g : W) :=
  ∃ F : Frame m → Frame m, Function.Injective F ∧
    ∀ x ∈ desc m h r, F x ∈ desc m (h+s) (r+s) ∧ act (F x) = act x * g

variable {g : W}

theorem bump (e : -1 ≤ g.height ∧ g.height ≤ 1) (b : ℤ → Bin m)
    (eq : ∀ j : ℤ, -(h:ℤ) ≤ j → j ≤ h → ∀ f : Bag m,
      edits (f+Finsupp.single (b j) 1) * T (j+g.height) = edits f * T j * g) :
    Push m h r 1 g := by
  refine ⟨fun x => (x.1+g.height,x.2+Finsupp.single (b x.1) 1),?_,?_⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ hp
    simp only [Prod.mk.injEq,add_left_inj] at hp
    obtain ⟨rfl,q⟩ := hp
    rw [add_right_cancel q]
  rintro ⟨j,f⟩ hx
  obtain ⟨⟨lo,hi⟩,tot⟩ := mem_desc.mp hx
  refine ⟨mem_desc.mpr ⟨by push_cast; omega,?_⟩,eq j lo hi f⟩
  simp [Finsupp.single_apply,sum_add_distrib,tot]

theorem push_lamp (le : h ≤ m) (b : Bool) :
    Push m h r 1 (if b then a else a⁻¹) := by
  have z : (if b then a else a⁻¹).height = 0 := by cases b <;> rfl
  refine bump (by rw [z]; omega) (fun j => some (pick m j,b)) ?_
  intro j l u f
  rw [z,add_zero]
  simpa only [pick_eq (m := m) (j := j) (by omega) (by omega)] using conjug f (pick m j) b

theorem push_shift {t : ℤ} (lo : -1 ≤ t) (hi : t ≤ 1) :
    Push m h r 1 (T t) := by
  refine bump ⟨lo,hi⟩ (fun _ => none) ?_
  intro j _ _ f
  rw [no_edit,mul_assoc,← T_add]
  rfl

theorem Push.mul {n : ℕ} {v : W} (a : Push m h r s g) (b : Push m (h+s) (r+s) n v) :
    Push m h r (s+n) (g*v) := by
  obtain ⟨f,hf,ok⟩ := a
  obtain ⟨q,hq,t⟩ := b
  refine ⟨q ∘ f,hq.comp hf,fun x hx => ?_⟩
  obtain ⟨u,w⟩ := t _ (ok x hx).1
  rw [add_assoc,add_assoc] at u
  exact ⟨u,by rw [Function.comp_apply,w,(ok x hx).2,mul_assoc]⟩

end LampDimension.Routes
