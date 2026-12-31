import Paper9.CutChange

/-! §2.3. A path code gives the motions relative to its initial point. Its domain is clopen, even with nontrivial stabilizers. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} 

namespace Match
variable {T : Finset G} {d : ℕ} {M N : Match G A B}

structure Code (G : Type) where
  a : ℕ → G
  b : ℕ → G

namespace Code
variable (s : Code G)
def l (x : X) (i : ℕ) := s.a i • x
def r (x : X) (i : ℕ) := s.b i • x
def fwd (i : ℕ) := s.b i * (s.a i)⁻¹
def back (i : ℕ) := s.b i * (s.a (i+1))⁻¹
omit [TopologicalSpace X] in
lemma go (i : ℕ) (x : X) : s.fwd i • s.l x i = s.r x i := by
  rw [fwd,l,r,mul_smul,inv_smul_smul]
omit [TopologicalSpace X] in
lemma ret (i : ℕ) (x : X) : s.back i • s.l x (i+1) = s.r x i := by
  rw [back,l,r,mul_smul,inv_smul_smul]

def Prefix (M : Match G A B) (T : Finset G) (d : ℕ) (x : X) :=
  (s.l x 0 ∈ A ∧ s.l x 0 ∉ M.src) ∧
  ∀ i < d, s.fwd i ∈ T ∧ s.r x i ∈ B ∧ s.l x (i+1) ∈ M.src ∧
    M.f (s.l x (i+1)) = s.back i

def Active (M : Match G A B) (T : Finset G) (d : ℕ) (x : X) :=
  s.Prefix M T d x ∧ s.fwd d ∈ T ∧ s.r x d ∈ B ∧ ¬ M.taken (s.r x d)

variable {s} {x : X}
lemma path (h : s.Active M T d x) : M.Path T d (s.l x) (s.r x) := by
  refine ⟨h.1.1,h.2.2.2,?_,?_⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl | l
    · exact ⟨⟨_,h.2.1,s.go i x⟩,h.2.2.1⟩
    obtain ⟨a,b,_⟩ := h.1.2 i l
    exact ⟨⟨_,a,s.go i x⟩,b⟩
  intro i hi
  obtain ⟨_,_,a,b⟩ := h.1.2 i hi
  exact ⟨a,by rw [b,ret]⟩

lemma old (u : Change T M N) (hc : M.Clean T d) (h : s.Active N T d x) : s.Active M T d x := by
  refine ⟨⟨⟨h.1.1.1,fun t => h.1.1.2 (u.left t)⟩,?_⟩,h.2.1,h.2.2.1,
    fun t => h.2.2.2 (u.right _ t)⟩
  intro i hi
  obtain ⟨a,b,_,e⟩ := h.1.2 i hi
  obtain ⟨f,g⟩ := u.same hc (path h) i hi
  exact ⟨a,b,f,g.symm.trans e⟩

variable [ContinuousConstSMul G X] [CompactSpace X]
lemma taken_lc (M : Match G A B) : IsLocallyConstant M.taken := by
  let F := range M.f
  let : Finite F := M.lc.range_finite.to_subtype
  let p (x : X) (g : F) := g.val⁻¹ • x ∈ M.src ∧ M.f (g.val⁻¹ • x) = g.val
  have l := vector p fun g => ((test M.op).comp₂ M.lc fun b a => b ∧ a = g.val).comp_continuous
    (continuous_const_smul _)
  have e : M.taken = fun x => ∃ g, p x g := by
    ext x
    constructor
    · rintro ⟨y,h,rfl⟩
      exact ⟨⟨_,mem_range_self y⟩,by simp [p,h]⟩
    rintro ⟨g,h,t⟩
    exact ⟨_,h,by rw [t,smul_inv_smul]⟩
  rw [e]
  exact l.comp (fun b => ∃ g, b g)

lemma domain (ha : IsClopen A) (hb : IsClopen B) (s : Code G) (M : Match G A B)
    (T : Finset G) (d : ℕ) : IsLocallyConstant (s.Active M T d) := by
  have k := ((test ha).comp₂ (test M.op) (fun a b => a ∧ ¬ b)).comp_continuous
    (continuous_const_smul (s.a 0))
  have q := ((test hb).comp₂ (taken_lc M) (fun a b => a ∧ ¬ b)).comp_continuous
    (continuous_const_smul (s.b d))
  let w (x : X) (i : Fin d) :=
    s.fwd i ∈ T ∧ s.r x i ∈ B ∧ s.l x (i.val+1) ∈ M.src ∧ M.f (s.l x (i.val+1)) = s.back i
  have v : IsLocallyConstant w := by
    refine vector _ fun i => ?_
    exact ((test hb).comp_continuous (continuous_const_smul (s.b i))).comp₂
      (((test M.op).comp₂ M.lc (fun h t => h ∧ t = s.back i)).comp_continuous
      (continuous_const_smul (s.a (i.val+1)))) (fun a b => s.fwd i ∈ T ∧ a ∧ b)
  have eq : s.Active M T d = fun x =>
      ((s.l x 0 ∈ A ∧ s.l x 0 ∉ M.src) ∧ ∀ i, w x i) ∧
        s.fwd d ∈ T ∧ s.r x d ∈ B ∧ ¬ M.taken (s.r x d) := by
    ext x
    simp only [Active,Prefix,Fin.forall_iff,w]
  rw [eq]
  exact (k.comp₂ v (fun a t => a ∧ ∀ i, t i)).comp₂ q (fun a b => a ∧ s.fwd d ∈ T ∧ b)

end Code
end Match
end Paper9.Cut
