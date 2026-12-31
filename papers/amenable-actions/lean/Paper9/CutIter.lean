import Paper9.CutAvoid

/-! §2.3. Iterate the slot map while recording the composite motion. It is injective wherever the destination has a match. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} 

namespace Packing
variable (p : Packing G A B (Fin m) (Fin m)) (u : X → G)

def walk : ℕ → Fin m → X → G × Fin m
  | 0, i, _ => (1,i)
  | k+1, i, x =>
    let w := walk k i x
    let v := p.step w.2 (w.1 • x)
    (u (v.1 • w.1 • x) * (v.1 * w.1),v.2)

def pos (k : ℕ) (i : Fin m) (x : X) := (p.walk u k i x).1 • x
def row (k : ℕ) (i : Fin m) (x : X) := (p.walk u k i x).2
def depart (k : ℕ) (i : Fin m) (x : X) := p.step (p.row u k i x) (p.pos u k i x)
def dest (k : ℕ) (i : Fin m) (x : X) := (p.depart u k i x).1 • p.pos u k i x

lemma zero (i : Fin m) (x : X) : p.pos u 0 i x = x := one_smul G x

lemma succ (k : ℕ) (i : Fin m) (x : X) :
    p.pos u (k+1) i x = u (p.dest u k i x) • p.dest u k i x := by
  simp only [pos,walk,mul_smul]
  rfl

lemma walk_lc [ContinuousConstSMul G X] (hu : IsLocallyConstant u) (k : ℕ) (i : Fin m) :
    IsLocallyConstant (p.walk u k i) := by
  induction k with
  | zero => exact .const _
  | succ k ih =>
    have h : IsLocallyConstant (p.depart u k i) :=
      branch (ih.comp Prod.snd) (f := fun j x => p.step j (p.pos u k i x))
        (fun j => (p.lc j).comp_continuous (move (ih.comp Prod.fst)))
    have c : Continuous (p.dest u k i) := by
      have a := move ((h.comp Prod.fst).comp₂ (ih.comp Prod.fst) (· * ·))
      unfold dest pos
      simpa only [mul_smul,Function.comp_apply] using a
    exact (hu.comp_continuous c).comp₂ (h.comp₂ ih fun v w => (v.1*w.1,v.2))
      (fun a b => (a*b.1,b.2))

variable {T : Finset G} {M : Match G A B} {q : ℕ}
    (good : ∀ i x, (p.step i x).1 ∈ T) (hc : M.Clean T q)
    (back : ∀ y, M.taken y → u y • y ∈ M.src ∧ M.f (u y • y) • u y • y = y)

include good hc back in
lemma valid (i : Fin m) (x : X) (hx : x ∈ A \ M.src) (k : ℕ) (hk : k ≤ q) :
    p.pos u k i x ∈ A ∧ M.Reach T k (p.pos u k i x) := by
  induction k with
  | zero => rw [zero]; exact ⟨hx.1,.start hx.1 hx.2⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have e : Match.Edge T (p.pos u k i x) (p.dest u k i x) :=
      ⟨_,good (p.row u k i x) (p.pos u k i x),rfl⟩
    have y := hc hk b e (p.into _ _ a)
    obtain ⟨hm,hh⟩ := back _ y
    rw [succ]
    exact ⟨M.sub hm,.step b hm (hh.symm ▸ e)⟩

end Packing
end Paper9.Cut
