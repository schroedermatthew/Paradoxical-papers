import Paper9.CutSweep
import Mathlib.Data.Finset.Prod

/-! §2.3. A finite set of codes for a prescribed length. This uses the finite range of the matching before the sweep. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} 

namespace Match
variable {T W : Finset G} {d : ℕ} {M : Match G A B}
namespace Code

def add (s : Code G) (d : ℕ) (g h : G) : Code G where
  a i := if i = d+1 then h⁻¹ * (g * s.a d) else s.a i
  b i := if i = d then g * s.a d else s.b i

variable {s : Code G} {x y : X} {g h : G}

lemma extend (p : s.Prefix M T d x) (g h : G) :
    (s.add d g h).Prefix M T d x := by
  refine ⟨by simpa [l,add] using p.1,?_⟩
  intro i hi
  have a : i ≠ d+1 := by omega
  have b : i ≠ d := by omega
  simpa [add,r,l,fwd,back,a,b] using p.2 i hi

lemma extra (p : s.Prefix M T d x) (hg : g ∈ T) (hy : y ∈ M.src)
    (he : g • s.l x d = M.f y • y) :
    (s.add d g (M.f y)).Prefix M T (d+1) x ∧
    (s.add d g (M.f y)).l x (d+1) = y := by
  have e : (s.add d g (M.f y)).r x d = M.f y • y := by
    simpa [r,l,add,mul_smul] using he
  have eq : (s.add d g (M.f y)).l x (d+1) = y := by
    unfold l add
    simp only [ite_true,mul_smul]
    rw [show g • s.a d • x = _ from he,inv_smul_smul]
  have u := extend p g (M.f y)
  refine ⟨⟨u.1,?_⟩,eq⟩
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with t | rfl
  · exact u.2 i t
  rw [eq,e]
  exact ⟨by simpa [fwd,add] using hg,M.into y hy,hy,by simp [back,add,← mul_assoc]⟩

def lists (T W : Finset G) : ℕ → Finset (Code G)
  | 0 => {⟨fun _ => 1,fun _ => 1⟩}
  | d+1 => (lists T W d ×ˢ T ×ˢ W).image fun v => v.1.add d v.2.1 v.2.2

lemma encode (hf : ∀ x ∈ M.src, M.f x ∈ W) (p : M.Reach T d y) :
    ∃ s ∈ lists T W d, ∃ x, s.Prefix M T d x ∧ s.l x d = y := by
  induction p with
  | @start x hx hu =>
    exact ⟨_,Finset.mem_singleton_self _,x,by simp [Prefix,l,hx,hu]⟩
  | @step d x z _ hz e ih =>
    obtain ⟨s,hs,y,a,rfl⟩ := ih
    obtain ⟨g,hg,b⟩ := e
    rw [lists]
    exact ⟨_,Finset.mem_image_of_mem (a := (s,g,M.f z)) _
      (Finset.mem_product.mpr ⟨hs,Finset.mem_product.mpr ⟨hg,hf _ hz⟩⟩),y,extra a hg hz b⟩

def finalList (T W : Finset G) (d : ℕ) :=
  (lists T W d ×ˢ T).image fun a => a.1.add d a.2 1

lemma endgame (hf : ∀ x ∈ M.src, M.f x ∈ W) (p : M.Reach T d y) {z}
    (e : Edge T y z) (hz : z ∈ B) (h : ¬ M.taken z) :
    ∃ s ∈ finalList T W d, ∃ x, s.Active M T d x := by
  obtain ⟨s,hs,x,a,rfl⟩ := encode hf p
  obtain ⟨g,hg,rfl⟩ := e
  refine ⟨_,Finset.mem_image_of_mem (a := (s,g)) _ (Finset.mem_product.mpr ⟨hs,hg⟩),x,extend a g 1,?_⟩
  simpa [fwd,add,r,l,mul_smul] using And.intro hg (And.intro hz h)

end Code
end Match
end Paper9.Cut
