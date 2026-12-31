import Paper6.InsertActualValues

/-! # §9.4. Keeping all prescriptions during simultaneous insertion

A prescription can be checked from the endpoint inside the hole.
For an incoming edge, check its reversed traversal there and then
use the already established skew symmetry of the pasted values.
-/

noncomputable section
namespace Paper6.Flow.Network
open Classical Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ E : Type} [Group Γ] {G : Network Γ E} (D : G.Dist)
  {J : ℕ → Shape Γ} {M L : ℕ → Set Γ} {n k : ℕ}

theorem same_holes {x : Γ}
    (h : ∀ i ≤ n, ∀ g, x ∈ hole J g i → (g ∈ L i ↔ g ∈ M i)) :
    x ∈ protectedAt J L k (n+1) ↔ x ∈ protectedAt J M k (n+1) := by
  constructor
  · rintro ⟨i,ki,hi,g,hg,hx⟩
    exact ⟨i,ki,hi,g,(h i (Nat.le_of_lt_succ hi) g hx).mp hg,hx⟩
  rintro ⟨i,ki,hi,g,hg,hx⟩
  exact ⟨i,ki,hi,g,(h i (Nat.le_of_lt_succ hi) g hx).mpr hg,hx⟩

/-- The full row after (M4), with the pattern and loop tests restored. -/
theorem Dist.paste_solution {W : ℕ → Γ → E → ℤ} {C a : ℤ}
    {S : Set Γ} {ρ d p p' : ℕ} {N : Γ → ℕ → Set Γ} {f g : E → ℤ} {u : Γ → E → ℤ}
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2*ρ + p+p'+2*(d+1) < D.d i j)
    (empty : M n = ∅) (old : G.Solution J M n k W C a f)
    (paths : G.short C (protectedAt J M k n) f d p)
    (single : ∀ i ∈ S, G.Solution J (N i) (n+1) k W C a (u i))
    (near : ∀ i ∈ S, ∀ x ∉ protectedAt J (N i) k (n+1), D.d x i ≤ ρ+p+(d+1) →
      ∀ y ∉ protectedAt J (N i) k (n+1), Reach G.adj (d+1) x y →
        Reach (G.free C (protectedAt J (N i) k (n+1)) (u i)) p' x y)
    (away : ∀ i ∈ S, ∀ x, ρ < D.d x i →
      G.agree (protectedAt J M k n) (protectedAt J (N i) k (n+1)) f (u i) x)
    (farM : ∀ x, (∀ i ∈ S, ρ < D.d x i) →
      ∀ j ≤ n, ∀ v, x ∈ hole J v j → (v ∈ L j ↔ v ∈ M j))
    (nearM : ∀ x i, i ∈ S → D.d x i ≤ ρ →
      ∀ j ≤ n, ∀ v, x ∈ hole J v j → (v ∈ L j ↔ v ∈ N i j))
    (farG : ∀ x, (∀ i ∈ S, ρ < D.d x i) → ∀ e, G.src e = x → g e = f e)
    (nearG : ∀ x i, i ∈ S → D.d x i ≤ ρ → ∀ e, G.src e = x → g e = u i e) :
    G.Solution J L (n+1) k W C a g ∧ G.short C (protectedAt J L k (n+1)) g d (max p p') := by
  have glue : D.pasted S ρ (protectedAt J M k n) f
      (fun i => protectedAt J (N i) k (n+1)) u (protectedAt J L k (n+1)) g :=
    ⟨fun x h => ⟨by rw [empty_top J k empty]; exact same_holes (farM x h),farG x h⟩,
      fun x i hi h => ⟨same_holes (nearM x i hi h),nearG x i hi h⟩⟩
  obtain ⟨ok,div,path⟩ := D.simultaneous _ _ _ _ _ _ sep old.valid old.div paths
    (fun i hi => (single i hi).valid) (fun i hi => (single i hi).div) near away glue
  have localFlow (e : E) : ∃ (U : ℕ → Set Γ) (z : E → ℤ), G.valid C z ∧
      (∀ e, G.src e = G.dst e → z e = 0) ∧ G.Fits J U (n+1) k W z ∧ g e = z e ∧
      ∀ j ≤ n, ∀ v, G.src e ∈ hole J v j → (v ∈ L j ↔ v ∈ U j) := by
    by_cases close : ∃ i ∈ S, D.d (G.src e) i ≤ ρ
    · obtain ⟨i,hi,dx⟩ := close
      have t := single i hi
      exact ⟨_,_,t.valid,t.loops,t.fits,nearG _ i hi dx e rfl,nearM _ i hi dx⟩
    push Not at close
    exact ⟨_,_,old.valid,old.loops,extend_fits old.fits empty,farG _ close e rfl,farM _ close⟩
  refine ⟨⟨ok,?_,div,?_⟩,path⟩
  · intro e he
    obtain ⟨_,_,_,loops,_,eq,_⟩ := localFlow e
    exact eq.trans (loops e he)
  intro j kj hj v hv e t
  rcases t with s|d
  · obtain ⟨_,_,_,_,fit,eq,marks⟩ := localFlow e
    exact eq.trans (fit j kj hj v ((marks j (Nat.le_of_lt_succ hj) v s).mp hv) e (.inl s))
  obtain ⟨_,z,valid,_,fit,eq,marks⟩ := localFlow (G.rev e)
  have rev := (ok e).2.symm.trans (eq.trans (valid e).2)
  exact (neg_inj.mp rev).trans
    (fit j kj hj v ((marks j (Nat.le_of_lt_succ hj) v d).mp hv) e (.inr d))

end Paper6.Flow.Network
