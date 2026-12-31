import LampDimension.Selection

/-! §4. The same winning ticket determines a cell and a local height. -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m h r s H : ℕ}
variable {X : Type} [MulAction W X] {Q : ℕ}
variable {f : X → Fin H → Fin Q} {y : X → X} {j : X → ℤ}

theorem heights (sel : Selects (desc m h r) f y j)
    (stab : ∀ x : X, ∀ g : W, g • x = x → g.height = 0)
    {x : X} {g : W} (eq : y x = y (g • x)) :
    j x = j (g • x) + g.height := by
  obtain ⟨u,_,a,b⟩ := (sel x).1
  obtain ⟨v,_,c,d⟩ := (sel (g • x)).1
  rw [a,c,land,land] at eq
  have e := stab x ((act u)⁻¹*(act v*g)) (by rw [mul_smul,mul_smul,← eq,inv_smul_smul])
  rw [mul_height,mul_height,show ((act u)⁻¹).height = -(act u).height from rfl] at e
  simp only [act,edits,mul_height,T,zero_add] at e
  omega

theorem cell_bound (sel : Selects (desc m h r) f y j)
    (le : h ≤ m) {R : ℕ} (rr : r ≤ R) :
    BoundedCell (↑(2*(R+4*m+m)) : ℝ) (Setoid.ker y) := by
  intro x z eq
  change y x = y z at eq
  obtain ⟨u,au,a,_⟩ := (sel x).1
  obtain ⟨v,av,b,_⟩ := (sel z).1
  rw [a,b,land,land] at eq
  refine ⟨(act v)⁻¹ * act u,?_,by rw [mul_smul,eq,inv_smul_smul]⟩
  rw [Nat.floor_natCast]
  exact short_mono (short_mul (short_inverse (act_short av)) (act_short au)) (by omega)

def clock (m : ℕ) (j : X → ℤ) (x : X) := (m:ℤ)-j x

theorem clock_bound (sel : Selects (desc m h r) f y j) (le : h ≤ m) (x : X) :
    0 ≤ clock m j x ∧ clock m j x ≤ ↑(2*m : ℕ) := by
  obtain ⟨d,hd,_,e⟩ := (sel x).1
  have t := (mem_desc.mp hd).1
  unfold clock
  omega

def simultaneous (s : ℕ) (R : Setoid X) (p : X → ℤ) (x : X) :=
  Holds s R x ∧ Reads (localMoves s) p x

theorem force (sel : Selects (desc m (h+s) (r+s)) f y j)
    (stab : ∀ x : X, ∀ g : W, g • x = x → g.height = 0)
    (em : m = h+2*s) (x : X)
    (good : Prio.Good (tickets H (desc m h r) x) (tickets H (desc m m (r+2*s)) x) f) :
    simultaneous s (Setoid.ker y) (clock m j) x := by
  obtain ⟨z,hz,win⟩ := good
  have all (g : W) (w : short s g) : y (g • x) = z.1 := by
    apply (sel _).2 _ (inner w (by omega) hz)
    have a := (push_word (r := r+s) w (show h+s+s ≤ m by omega)).sub x H
    rw [show h+s+s = m by omega,show r+s+s=r+2*s by omega] at a
    exact fun v hv => win v (a hv)
  have e : y x = z.1 := by simpa using all _ (short_one s)
  refine ⟨fun g w => e.trans (all _ w).symm,?_⟩
  rintro _ _ ⟨g,w,rfl,rfl⟩
  have he := heights sel stab (e.trans (all _ w).symm)
  unfold clock
  omega

end LampDimension.Routes
