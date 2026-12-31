import FiniteSeries.Chain
import FiniteSeries.Tower

/-! # §2.3. Width at the preceding term and extraction of the finite data -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Paint

variable {K N M : Subgroup G} {U W T : Finset G} {S : Alphabet G}

/-- A set of representatives for the image of E modulo N. -/
def Reps (E N : Subgroup G) (Y : Finset G) :=
  (∀ y ∈ Y, y ∈ E) ∧ ∀ g ∈ E, ∃ y ∈ Y, g*y⁻¹ ∈ N

/-- Integer form of (1). For each p one can go arbitrarily far out
and bound the order at pn by a binary tower of height n. -/
def Slow (N M : Subgroup G) :=
  ∀ U : Finset G, (∀ a ∈ U, a ∈ M) → ∀ (S : Alphabet G) (p m : ℕ),
    ∃ n ≥ m, ∃ Y : Finset G, Reps (Gen U S (p*n)) N Y ∧ Y.card ≤ tower 1 n

theorem wide [N.Normal] (sk : ∀ a ∈ K, a ∈ S.T)
    {Y A : Finset G} (ka : ∀ a, a ∈ A ↔ a ∈ K)
    {i r : ℕ} (l : 2*i+1 ≤ r) (h : Reps (Gen U S r) N Y) (T : Finset G) :
    Width (J K U S i) N T (T * insert 1 Y * A) := by
  let V := insert (1:G) Y
  have eq (t y b) (ht : t ∈ T) (hy : y ∈ V) (hb : b ∈ K) : t*y*b ∈ T*V*A :=
    Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr ⟨_,ht,_,hy,rfl⟩,_,(ka _).mpr hb,rfl⟩
  refine ⟨fun t ht => by simpa using eq t 1 1 ht (Finset.mem_insert_self ..) K.one_mem,?_⟩
  intro w hw a ha
  obtain ⟨v,hv,b,hb,rfl⟩ := Finset.mem_mul.mp hw
  obtain ⟨t,ht,y,hy,rfl⟩ := Finset.mem_mul.mp hv
  obtain ⟨q,hq,f⟩ := decompose sk ((J K U S i).mul_mem (k_sub K U S i ((ka _).mp hb)) ha)
  have yy : y ∈ Gen U S r := by
    rcases Finset.mem_insert.mp hy with rfl|m
    · exact (Gen _ _ _).one_mem
    exact h.1 _ m
  obtain ⟨z,hz,ez⟩ := h.2 _ ((Gen U S r).mul_mem yy (gen_mono U S l f))
  refine ⟨_,eq _ _ _ ht (Finset.mem_insert_of_mem hz) hq,1,(J _ _ _ _).one_mem,?_⟩
  rw [show t*y*b*a*(t*z*q)⁻¹*1⁻¹ = t*(y*(b*a*q⁻¹)*z⁻¹)*t⁻¹ by group]
  exact Subgroup.Normal.conj_mem _ ez _

variable {Q : Type} [Group Q] {π : G →* Q} {D : Balls G}

theorem interior (D : Balls G) :
    ∃ R : Subgroup G, ∀ g, g ∈ R ↔ D.inside g := by
  let R : Subgroup G := {
    carrier := {g | D.inside g}
    one_mem' := ⟨0,D.one _⟩
    mul_mem' := by
      rintro x y ⟨i,h⟩ ⟨j,k⟩
      exact ⟨_,D.mul h k⟩
    inv_mem' := by
      rintro x ⟨i,h⟩
      exact ⟨_,D.inv h⟩ }
  exact ⟨R,fun _ => Iff.rfl⟩

theorem err_sub {R : Subgroup G} (u : ∀ g ∈ U, g ∈ R)
    (s : ∀ g ∈ S.T, g ∈ R) (i : ℕ) : Gen U S i ≤ R := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨w,hw,a,ha,rfl⟩
  have e : w ∈ R := by
    clear ha
    induction i generalizing w with
    | zero =>
      rw [pow_zero,Finset.mem_one] at hw
      exact hw.symm ▸ R.one_mem
    | succ i ih =>
      rw [pow_succ] at hw
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hw
      exact R.mul_mem (ih _ hx) (s y hy)
  exact R.mul_mem (R.mul_mem e (u a ha)) (R.inv_mem e)

theorem j_sub (k : K ≤ π.ker) (u : ∀ g ∈ U, g ∈ π.ker) (S : Alphabet G) (i : ℕ) :
    J K U S i ≤ π.ker := by
  apply (Subgroup.closure_le _).mpr
  apply union_subset k
  rintro _ ⟨w,_,a,ha,rfl⟩
  exact Subgroup.Normal.conj_mem _ (u a ha) _

theorem errors_of_width (f : (↑K : Set G).Finite) (w : Width K M T W)
    {R : Subgroup G} (k : K ≤ R) (v : ∀ t ∈ W, t ∈ R) :
    ∃ U : Finset G, (∀ g ∈ U, g ∈ M) ∧ (∀ g ∈ U, g ∈ R) ∧
      ∀ t ∈ W, ∀ a ∈ K, ∃ u ∈ W, ∃ b ∈ K, t*a*u⁻¹*b⁻¹ ∈ U := by
  let A := f.toFinset
  let U := (W*A*W⁻¹*A⁻¹).filter fun g => g ∈ M ∧ g ∈ R
  refine ⟨U,fun _ h => (Finset.mem_filter.mp h).2.1,fun _ h =>
    (Finset.mem_filter.mp h).2.2,?_⟩
  intro t ht a ha
  obtain ⟨u,hu,b,hb,h⟩ := w.2 t ht a ha
  have ma (g) (hg : g ∈ K) : g ∈ A := f.mem_toFinset.mpr hg
  refine ⟨u,hu,b,hb,Finset.mem_filter.mpr ⟨?_,h,?_⟩⟩
  · exact Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr ⟨_,Finset.mem_mul.mpr
      ⟨_,ht,_,ma a ha,rfl⟩,_,Finset.mem_inv.mpr ⟨_,hu,rfl⟩,rfl⟩,_,
        Finset.mem_inv.mpr ⟨_,ma b hb,rfl⟩,rfl⟩
  · exact R.mul_mem (R.mul_mem (R.mul_mem (v _ ht) (k ha)) (R.inv_mem (v _ hu)))
      (R.inv_mem (k hb))

end Paint
end FiniteSeries
