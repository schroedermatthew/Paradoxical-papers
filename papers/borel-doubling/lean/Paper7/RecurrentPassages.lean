import Paper7.RecurrentDirection
import Paper7.RecurrentDispatch

/-! # Paper 7 §§6.2 and 6.4. Reading walks on the actual tree

The quotient remembers signed slots, so the first repetition can
give a loop or a pair of parallel edges. On a free play each letter
of a route is tested by reversing the prefix up to the observed vertex.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent
variable {n : ℕ}

namespace Direction

/-- The segment from i to j closes a simple cycle. All previous vertices
are distinct and even the closing transition avoids reversal. -/
theorem simple_cycle {x : Z n} (hx : x ∉ freePart n) :
    ∃ a : Z n → Slot, ∃ i j : ℕ, i < j ∧ (go a)^[j] x = (go a)^[i] x ∧
      InjOn (fun r : ℕ => (go a)^[r] x) (Iio j) ∧
      ∀ r, a ((go a)^[r+1] x) ≠ rev (a ((go a)^[r] x)) := by
  obtain ⟨a,ha⟩ := table hx
  obtain ⟨ok,i,p,pos,rep⟩ := ha.domain
  have ex : ∃ j : ℕ, ∃ i < j, (go a)^[j] x = (go a)^[i] x :=
    ⟨i+p,i,by omega,rep⟩
  obtain ⟨s,hs,e⟩ := Nat.find_spec ex
  refine ⟨a,s,_,hs,e,?_,ok⟩
  intro u hu v hv h
  rcases lt_trichotomy u v with lt|eq|gt
  · exact (Nat.find_min ex hv ⟨u,lt,h.symm⟩).elim
  · exact eq
  · exact (Nat.find_min ex hu ⟨v,gt,h⟩).elim

end Direction

namespace Walk

/-- The local sum is the endpoint height minus the actual starting height. -/
theorem height_eq (x : Z n) (v : Γ) (w : Word) :
    height w (v⁻¹ • x) = heightAt x (v * FreeGroup.mk w) - heightAt x v := by
  induction w generalizing v with
  | nil => simp [height,← FreeGroup.one_eq_mk]
  | cons a w ih =>
    have atV : rise a (v⁻¹ • x) = delta x v a := by simp [rise,delta]
    have step : moveTo a (v⁻¹ • x) = (v * edge a)⁻¹ • x := by
      rw [moveTo,mul_inv_rev,mul_smul]
    rw [height,atV,step,ih,height_step,show FreeGroup.mk (a::w) =
      edge a * FreeGroup.mk w from rfl,← mul_assoc]
    omega

/-- An occurrence is specified by a prefix, a letter and a remaining suffix. -/
def cuts : Word → List (Word × Slot × Word)
  | [] => []
  | a::w => ([],a,w)::(cuts w).map (fun c => (a::c.1,c.2))

theorem mem_cuts (w p : Word) (a : Slot) (s : Word) :
    (p,a,s) ∈ cuts w ↔ w = p ++ a::s := by
  induction w generalizing p with
  | nil => simp [cuts]
  | cons b w ih =>
    cases p with
    | nil => simp [cuts,eq_comm]
    | cons c p =>
      simp only [cuts,List.mem_cons,List.mem_map,List.cons_append,Prod.mk.injEq,List.cons.injEq]
      constructor
      · rintro (⟨h,_⟩|⟨⟨u,d,r⟩,m,h⟩)
        · cases h
        · obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := h
          exact ⟨rfl,(ih _).mp m⟩
      · rintro ⟨rfl,e⟩
        exact .inr ⟨(p,a,s),(ih _).mpr e,by simp⟩

def contribution (f : Z n → ℤ) (c : Slot) (t : ℤ) (x : Z n)
    (r : Word × Slot × Word) : ℤ :=
  let (p,a,s) := r
  (if c = a ∧ height (a::s) x ≤ t then f (FreeGroup.mk p • x) else 0) -
    (if c = rev a ∧ height s x ≤ t then f (FreeGroup.mk (p++[a]) • x) else 0)

/-- Positive crossings recover the start by reversing p. Negative crossings
recover it by reversing p followed by the crossing letter. -/
theorem field_cuts (w : Word) (f : Z n → ℤ) (c : Slot) (t : ℤ) (x : Z n) :
    field w f c t x = ((cuts w).map (contribution f c t x)).sum := by
  induction w generalizing f with
  | nil => simp [field,cuts]
  | cons a w ih =>
    have push_eq (p : Word) : push a f (FreeGroup.mk p • x) =
        f (FreeGroup.mk (a::p) • x) := by
      rw [push,comp_apply,moveTo,edge_rev,inv_inv,← mul_smul]
      rfl
    have shift : contribution f c t x ∘
        (fun r : Word × Slot × Word => (a::r.1,r.2)) = contribution (push a f) c t x := by
      funext ⟨p,b,s⟩
      simp only [comp_apply,contribution,push_eq,List.cons_append]
    rw [field,ih,cuts,List.map_cons,List.sum_cons,List.map_map,shift]
    have pe : push a f x = f (FreeGroup.mk [a] • x) := by
      simpa only [← FreeGroup.one_eq_mk,one_smul] using push_eq []
    simp only [contribution,base,← FreeGroup.one_eq_mk,one_smul,List.nil_append,pe,ite_and]

end Walk
end Paper7.Recurrent
