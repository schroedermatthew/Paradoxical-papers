import Paper6.InsertActualPaste
import Paper6.MarkActualGreedyLocal

/-! # §9.4. The simultaneous map for one row

All rows and divisors use the same chosen sites over the base. The
input Z may be a product B × Z_d. Only its projection to B is used
to test admissibility and choose the locations of the copies.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Board Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B Z : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {m ℓ : ℕ} {S : Finset Γ} (A : Graph Γ B m ℓ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H)
  (D : Proper (S ∪ A.T.image Inv.inv)) [ContinuousConstSMul Γ B] (C : ℕ → ℕ)
  [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B]
  [TopologicalSpace Z] [MulAction Γ Z] [ContinuousConstSMul Γ Z]
  (hf : Paper1.IsFreeAction Γ B)
  {J : ℕ → Shape Γ} {Y : ℕ → Set B} {n k d ρ p p' : ℕ}
  {ws : ℕ → (A.rulesI hs H inc stay C).space}

local notation "G" => A.network S hs H inc stay
local notation "W" => A.copyI hs H inc stay C ws k
local notation "M" => Greedy.marks D hf J Y n
local notation "nextM" => Greedy.single D hf J Y n
local notation "L" => Greedy.marks D hf J Y (n+1)

/-- A simultaneous continuous equivariant map satisfying the equations,
all prescribed values and the new short-path bound (M4). -/
theorem pasteI (hr : Geometry D J (n+1)) (cl : IsClopen (Y n))
    (lo : Greedy.spread D J n ≤ ρ) (sep : 2*ρ + p + p' + 2*(d+1) ≤ (J n).R)
    (base : C(Z,B)) (eb : ∀ (a : Γ) z, base (a • z) = a • base z)
    (f u : C(Z,Traversal Γ S m → ℤ))
    (empty : ∀ b, M b n = ∅)
    (ef : ∀ (a : Γ) z e, f (a • z) (move a e) = f z e)
    (old : ∀ z, (G (base z)).Solution J (M (base z)) n k W (C k) ((k:ℤ)+1) (f z))
    (paths : ∀ z, (G (base z)).short (C k) (protectedAt J (M (base z)) k n) (f z) d p)
    (single : ∀ z, base z ∈ Y n → (G (base z)).Solution J (nextM (base z)) (n+1)
        k W (C k) ((k:ℤ)+1) (u z))
    (away : ∀ z, base z ∈ Y n → ∀ x, ρ < D.d x 1 → (G (base z)).agree
        (protectedAt J (M (base z)) k n) (protectedAt J (nextM (base z)) k (n+1)) (f z) (u z) x)
    (near : ∀ z, base z ∈ Y n → ∀ x ∉ protectedAt J (nextM (base z)) k (n+1),
        D.d x 1 ≤ ρ + p + (d+1) → ∀ y ∉ protectedAt J (nextM (base z)) k (n+1),
        Reach (G (base z)).adj (d+1) x y →
        Reach ((G (base z)).free (C k) (protectedAt J (nextM (base z)) k (n+1)) (u z)) p' x y) :
    ∃ g : C(Z,Traversal Γ S m → ℤ), (∀ (a : Γ) z e, g (a • z) (move a e) = g z e) ∧
      (∀ z, (G (base z)).Solution J (L (base z)) (n+1) k W (C k) ((k:ℤ)+1) (g z)) ∧
      (∀ z, (G (base z)).short (C k) (protectedAt J (L (base z)) k (n+1)) (g z) d (max p p')) := by
  let F := Greedy.sites D hf J Y n cl
  have room : 2*ρ ≤ (J n).R := by omega
  obtain ⟨g,eg,fg,ng⟩ := A.paste_values hs H inc stay D F base eb f u room ef
  refine ⟨g,eg,forall_and.mp ?_⟩
  intro z
  let b := base z
  let T := Greedy.top D hf J Y n b
  let holes (a : Γ) := back a⁻¹ (nextM (a⁻¹ • b))
  let value (a : Γ) (e : Traversal Γ S m) := u (a⁻¹ • z) (move a⁻¹ e)
  have adm (a : Γ) (ha : a ∈ T) : base (a⁻¹ • z) ∈ Y n := by
    rw [eb]
    exact Greedy.top_admissible ha
  have sol (a : Γ) (ha : a ∈ T) :
      (G b).Solution J (holes a) (n+1) k W (C k) ((k:ℤ)+1) (value a) := by
    have ok := single _ (adm a ha)
    rw [eb] at ok
    apply A.solution_back hs H inc stay ok
    intro i g v e
    simp [copyI]
  have reach (a : Γ) (ha : a ∈ T) (x : Γ) (hx : x ∉ protectedAt J (holes a) k (n+1))
      (dx : D.d x a ≤ ρ+p+(d+1)) (y : Γ) (hy : y ∉ protectedAt J (holes a) k (n+1))
      (path : Reach (G b).adj (d+1) x y) :
      Reach ((G b).free (C k) (protectedAt J (holes a) k (n+1)) (value a)) p' x y := by
    have nx := near _ (adm a ha)
    rw [eb] at nx
    have dd : D.d (a⁻¹*x) 1 ≤ ρ+p+(d+1) := by simpa using (D.left a⁻¹ x a).trans_le dx
    exact A.path_back hs H inc stay (nx (a⁻¹*x) (fun h => hx ((back_protection _ _).mpr h))
      dd (a⁻¹*y) (fun h => hy ((back_protection _ _).mpr h)) (A.adj_move hs H inc stay path a⁻¹))
  have off (a : Γ) (ha : a ∈ T) (x : Γ) (dx : ρ < D.d x a) :
      (G b).agree (protectedAt J (M b) k n) (protectedAt J (holes a) k (n+1))
        (f z) (value a) x := by
    have dd : ρ < D.d (a⁻¹*x) 1 := by simpa using dx.trans_eq (D.left a⁻¹ x a).symm
    have ax := away _ (adm a ha) _ dd
    rw [eb] at ax
    have oldM (i) (v) : v ∈ M b i ↔ a⁻¹*v ∈ M (a⁻¹ • b) i := by
      rw [Greedy.marks_shift,inv_inv,mul_inv_cancel_left]
    refine ⟨(protection_shift J a⁻¹ k n x oldM).trans
      (ax.1.trans (back_protection _ _).symm),?_⟩
    intro e he
    exact (ef a⁻¹ z e).symm.trans (ax.2 _ (by rw [A.src_move hs H inc stay]; exact congrArg (a⁻¹ * ·) he))
  exact (A.distance S hs H inc stay b D).paste_solution
    (S := T) (ρ := ρ) (N := holes) (u := value)
    (fun a ha v hv ne => sep.trans_lt (F.sep _ _ ha _ hv ne))
    (empty _) (old z) (paths z) sol reach off
    (fun x out i hi a hx => Greedy.far hf hr Y lo out hi hx)
    (fun x a ha dx i hi v hx => Greedy.near hf hr Y lo room ha dx hi hx)
    (fg z) (ng z)

end Paper6.Flow.Graph
