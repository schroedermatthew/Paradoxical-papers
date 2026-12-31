import Paper6.BaseChanges

/-! # Simultaneous continuation in the first q+1 generators (§10.3)
Both paths advance a layer at each step. The exponent sum distinguishes
the positive words even when the layers have wrapped round. -/

namespace Paper6.Ray
open Set Filter
variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {m h k : ℕ}
  (φ : FreeGroup (Fin m) →* Γ) (I : C(X,ℤ)) (A : ZMod k → C(X,ℤ))

def Step (x : X) (i : ZMod k) (j : Fin m) : Prop :=
  I ((φ (FreeGroup.of j))⁻¹ • x) = 1 ∧ A (i+1) ((φ (FreeGroup.of j))⁻¹ • x) = A i x

/-- The implication (25), with m = q+1. -/
def Many (h : ℕ) (x : X) : Prop :=
  I x = 1 → ∀ i, ∃ s : Finset (Fin m), m-h ≤ s.card ∧ ∀ j ∈ s, Step φ I A x i j

theorem overlap (hm : m = 2*h+5) (s t : Finset (Fin m))
    (hs : m-h ≤ s.card) (ht : m-h ≤ t.card) : 5 ≤ (s ∩ t).card := by
  have a := Finset.card_union_add_card_inter s t
  have b := Finset.card_le_univ (s ∪ t)
  rw [Fintype.card_fin] at b
  omega

theorem common (hm : m = 2*h+5) (ok : ∀ x, Many φ I A h x)
    {x y : X} (hx : I x = 1) (hy : I y = 1) (i : ZMod k) :
    ∃ j, Step φ I A x i j ∧ Step φ I A y i j := by
  obtain ⟨s,hs,ps⟩ := ok x hx i
  obtain ⟨t,ht,pt⟩ := ok y hy i
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5) (overlap hm s t hs ht))
  exact ⟨j,ps j (Finset.mem_inter.mp hj).1,pt j (Finset.mem_inter.mp hj).2⟩

variable [NeZero k]

/-- Initial coefficients coincide for active points that agree eventually
on every finite test. The next successful index may vary with the pair. -/
theorem agree (hm : m = 2*h+5) (inj : Function.Injective φ)
    (ok : ∀ x, Many φ I A h x) {x y : X} (hx : I x = 1) (hy : I y = 1)
    (near : ∀ O : Set X, IsClopen O →
      ∀ᶠ g : Γ in cofinite, (g⁻¹ • x ∈ O ↔ g⁻¹ • y ∈ O)) (i : ZMod k) :
    A i x = A i y := by
  classical
  let len : FreeGroup (Fin m) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  let W := {p : FreeGroup (Fin m) × ZMod k //
    I ((φ p.1)⁻¹ • x) = 1 ∧ I ((φ p.1)⁻¹ • y) = 1 ∧
    A p.2 ((φ p.1)⁻¹ • x) = A i x ∧ A p.2 ((φ p.1)⁻¹ • y) = A i y}
  let init : W := ⟨(1,i),by simp [hx,hy]⟩
  have move (p : W) : ∃ j : Fin m, Step φ I A ((φ p.val.1)⁻¹ • x) p.val.2 j ∧
       Step φ I A ((φ p.val.1)⁻¹ • y) p.val.2 j :=
    common φ I A hm ok p.property.1 p.property.2.1 p.val.2
  choose letter good using move
  let advance (p : W) : W := ⟨(p.val.1 * FreeGroup.of (letter p),p.val.2+1), by
    obtain ⟨⟨a,b⟩,c,d⟩ := good p
    simp only [map_mul,mul_inv_rev,mul_smul]
    exact ⟨a,c,b.trans p.property.2.2.1,d.trans p.property.2.2.2⟩⟩
  let path (n : ℕ) := advance^[n] init
  let g := fun n => φ (path n).val.1
  have length (n : ℕ) : (len (path n).val.1).toAdd = (n : ℤ) := by
    induction n with
    | zero => simp [path,init]
    | succ n ih =>
      have hpath : path (n+1) = advance (path n) := Function.iterate_succ_apply' _ _ _
      rw [hpath]
      change (len ((path n).val.1 * FreeGroup.of (letter (path n)))).toAdd = _
      rw [map_mul]
      change (len (path n).val.1).toAdd + (len (FreeGroup.of (letter (path n)))).toAdd = _
      rw [ih]
      simp [len]
  have distinct : Function.Injective g := by
    intro r s eq
    have l : (len (path r).val.1).toAdd = (len (path s).val.1).toAdd :=
      congrArg (fun w => (len w).toAdd) (inj eq)
    rw [length,length] at l
    exact_mod_cast l
  have tail : ∀ᶠ g : Γ in cofinite, ∀ l,
      A l (g⁻¹ • x) = A i x ↔ A l (g⁻¹ • y) = A i x := by
    apply eventually_all.mpr
    intro l
    exact near _ ((isClopen_discrete ({A i x} : Set ℤ)).preimage (A l).continuous)
  have u : ∀ᶠ n : ℕ in cofinite, ∀ l,
      A l ((g n)⁻¹ • x) = A i x ↔ A l ((g n)⁻¹ • y) = A i x :=
    mem_cofinite.mpr ((mem_cofinite.mp tail).preimage distinct.injOn)
  obtain ⟨n,hn⟩ := u.exists
  exact ((hn _).mp (path n).property.2.2.1).symm.trans (path n).property.2.2.2

/-- Use (iii) on the two clopen neighborhoods fixing activity and the initial
coefficients. This needs finite changes only on an approximation of the base. -/
theorem fixed_layer (hm : m = 2*h+5) (inj : Function.Injective φ)
    (ok : ∀ x, Many φ I A h x) (change : Base.FiniteChanges Γ X)
    {x y : X} (hx : I x = 1) (hy : I y = 1) (i : ZMod k) : A i x = A i y := by
  let U (a : ℤ) := I ⁻¹' {1} ∩ A i ⁻¹' {a}
  have cl (a) : IsClopen (U a) :=
    ((isClopen_discrete _).preimage I.continuous).inter
      ((isClopen_discrete _).preimage (A i).continuous)
  obtain ⟨w,⟨hw,ew⟩,z,⟨hz,ez⟩,near⟩ :=
    change _ _ (cl (A i x)) (cl (A i y)) ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact (show A i w = A i x from ew).symm.trans ((agree φ I A hm inj ok hw hz near i).trans ez)

theorem all_layers (hm : m = 2*h+5) (inj : Function.Injective φ)
    (ok : ∀ x, Many φ I A h x) (change : Base.FiniteChanges Γ X) :
    ∃ a : ℤ, ∀ x, I x = 1 → ∀ i, A i x = a := by
  by_cases ne : ∃ x, I x = 1
  · obtain ⟨x,hx⟩ := ne
    refine ⟨A 0 x,fun y hy i => ?_⟩
    have chain (n : ℕ) : A (n : ZMod k) x = A 0 x := by
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨j,⟨act,edge⟩,_⟩ := common φ I A hm ok hx hx (n : ZMod k)
        rw [Nat.cast_succ, fixed_layer φ I A hm inj ok change hx act, edge, ih]
    rw [fixed_layer φ I A hm inj ok change hy hx, ← ZMod.natCast_zmod_val i]
    exact chain _
  · exact ⟨0,fun x hx => (ne ⟨x,hx⟩).elim⟩

end Paper6.Ray
