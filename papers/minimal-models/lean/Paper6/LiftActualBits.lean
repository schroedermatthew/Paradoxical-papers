import Paper6.LiftActual

/-! # The missing divergence in fixed-edge coordinates (§10.2)

Moving an incoming edge to the identity translates its point by
the positive generator and takes its layer to the predecessor. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Grove Paper5.Exterior Paper6.Flow Paper6.Ray

variable {Γ X L C : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {m h q : ℕ} {d : Basis Γ m} {advance : Equiv.Perm L}

private theorem sum_slots {ι W : Type} [Fintype ι] (U : Finset W) (f : W → ℤ) (s : ι → W)
    (inj : Function.Injective s) (ne : ∀ w, f w ≠ 0 → w ∈ U ∧ ∃ j, s j = w) :
    ∑ w ∈ U, f w = ∑ j, f (s j) := by
  rw [← sum_image inj.injOn]
  trans ∑ w ∈ U ∪ univ.image s, f w
  · exact sum_subset subset_union_left (fun w _ hn => by_contra fun e => hn (ne _ e).1)
  symm
  apply sum_subset subset_union_right
  intro w _ hn
  by_contra e
  obtain ⟨j,hj⟩ := (ne w e).2
  exact hn (mem_image.mpr ⟨j,mem_univ _,hj⟩)

def back (d : Basis Γ m) (advance : Equiv.Perm L) (v : V Γ L) (j : Index m) : V Γ L :=
  ⟨v.pos * (d.pos j)⁻¹, advance.symm v.layer⟩

theorem back_injective (v : V Γ L) : Function.Injective (back d advance v) := by
  intro i j h
  have e : v.pos * (d.pos i)⁻¹ = v.pos * (d.pos j)⁻¹ := congrArg V.pos h
  exact (Prod.mk.inj (d.injective (show d.step (i,true) = d.step (j,true)
    from inv_injective (mul_left_cancel e)))).1

namespace Selection
variable [ContinuousConstSMul Γ X] [Fintype L] (P : Selection X L d advance)

theorem bit_edge (z : P.hyp.family.Whole) (v w : V Γ L)
    (hne : P.hyp.family.bit (v,w) z.val ≠ 0) :
    edge d advance P.chosen z.val.val.1 v w := by
  rw [Family.bit_apply] at hne
  split at hne
  · rename_i e
    exact e.1
  contradiction

/-- Terms outside the possible incident slots vanish. -/
theorem split_bits (z : P.hyp.family.Whole) (v : V Γ L) :
    let G := P.hyp.family
    ∑ w ∈ G.nbr v, (G.bit (v,w) z.val - G.bit (w,v) z.val) =
      ∑ j, (G.bit (v,go d advance v j) z.val - G.bit (back d advance v j,v) z.val) := by
  intro G
  rw [sum_sub_distrib,sum_sub_distrib]
  congr 1
  · apply sum_slots _ (fun w => G.bit (v,w) z.val) _ (go_injective d advance v)
    intro w hn
    have e := P.bit_edge z v w hn
    refine ⟨G.bound (.inl e),?_⟩
    obtain ⟨j,_,rfl⟩ := e
    exact ⟨j,rfl⟩
  apply sum_slots _ (fun w => G.bit (w,v) z.val) _ (back_injective v)
  intro w hn
  have e := P.bit_edge z w v hn
  refine ⟨G.bound (.inr e),?_⟩
  obtain ⟨j,_,rfl⟩ := e
  exact ⟨j,by simp [back,go]⟩

end Selection

namespace Residual
variable [ContinuousConstSMul Γ X] [Fintype C] {K : C → ℕ} [∀ c, NeZero (K c)]
  (R : Residual X d K h q)

abbrev Omega := R.selection.hyp.family.Whole

def proj : C(R.Omega,X) := R.selection.hyp.family.stopProj.comp R.selection.hyp.family.includeWhole

theorem proj_smul (g : Γ) (z : R.Omega) : R.proj (g • z) = g • R.proj z := rfl

def root (c : C) (i : Fin (K c)) : V Γ (Layers K) :=
  ⟨1,⟨c,ZMod.finEquiv _ i⟩⟩

def correction (c : C) (i : Fin (K c)) (j : Index m) : C(R.Omega,ℤ) :=
  let v : V Γ (Layers K) := root c i
  (R.selection.hyp.family.bit (v,go d (cycle K) v j)).comp R.selection.hyp.family.includeWhole

theorem incoming (c : C) (i : Fin (K c)) (j : Index m) (z : R.Omega) :
    let v : V Γ (Layers K) := root c i
    R.selection.hyp.family.bit (back d (cycle K) v j,v) z.val =
      R.correction c (prev (K c) i) j (d.pos j • z) := by
  intro v
  let w : V Γ (Layers K) := root c (prev (K c) i)
  have e : d.pos j • (back d (cycle K) v j,v) = (w,go d (cycle K) w j) := by
    change (V.mk (d.pos j * (1 * (d.pos j)⁻¹)) ((cycle K).symm v.layer),
      V.mk (d.pos j * 1) v.layer) = _
    simp [cycle,go,w,v,root,prev]
  have eq := R.selection.hyp.family.bit_smul (d.pos j) z.val (back d (cycle K) v j,v)
  rw [e] at eq
  exact eq.symm

/-- The actual fixed-edge correction has the prescribed residual divergence. -/
theorem correction_div (c : C) (i : Fin (K c)) (z : R.Omega) :
    ∑ j, (R.correction c i j z - R.correction c (prev (K c) i) j (d.pos j • z)) =
      R.r ⟨c,ZMod.finEquiv _ i⟩ (R.proj z) := by
  let v : V Γ (Layers K) := root c i
  have e := R.end_balance z ⟨c,ZMod.finEquiv _ i⟩
  dsimp only at e
  refine Eq.trans ?_ e
  refine Eq.trans ?_ (R.selection.split_bits z v).symm
  refine sum_congr rfl fun j _ => ?_
  exact congrArg (R.correction c i j z - ·) (R.incoming c i j z).symm

/-- A nonzero bit is one and has both endpoints active. -/
theorem correction_support (c : C) (i : Fin (K c)) (j : Index m) (z : R.Omega)
    (hne : R.correction c i j z ≠ 0) :
    R.correction c i j z = 1 ∧ R.I c (R.proj z) = 1 ∧ R.I c ((d.pos j)⁻¹ • R.proj z) = 1 := by
  let v : V Γ (Layers K) := root c i
  have e := R.selection.bit_edge z v (go d (cycle K) v j) hne
  obtain ⟨t,ht,he⟩ := e
  obtain rfl := go_injective d (cycle K) v he
  have sel : t ∈ R.selection.chosen (R.proj z) v.layer := by
    change t ∈ R.selection.chosen ((1 : Γ)⁻¹ • R.proj z) v.layer at ht
    simpa using ht
  refine ⟨?_,R.selection.source _ _ _ sel,R.selection.target _ _ _ sel⟩
  change R.selection.hyp.family.bit (v,go d (cycle K) v t) z.val = 1
  rw [Family.bit_apply]
  split
  · rfl
  rename_i no
  exact (hne ((Family.bit_apply _ _ _).trans (ite_eq_right no))).elim

end Residual
end Paper6.Lift
