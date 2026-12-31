import ExceptionalSets.Returns

/-! §2. Expand a normalized word in chronological order.
For a reversed step the forward prefixes are traversed from the new endpoint. -/
open Set
noncomputable section
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {a : ℤ_[p]ˣ} {L : Set ℤ_[p]}

/-- Every prefix has a single global slope, including at inverse steps. -/
theorem Path.linear (v : Path (generators a)) (i : ℕ) (hi : i ≤ v.len) :
    ∃ q : ℤ_[p], ∀ x y, v.atTime i x - v.atTime i y = q*(x-y) := by
  induction i with
  | zero => exact ⟨1,fun x y => by rw [v.start,v.start,one_mul]⟩
  | succ i ih =>
    obtain ⟨q,hq⟩ := ih (by omega)
    obtain ⟨b,edge⟩ := v.step i hi
    have slope (x y : ℤ_[p]) : generators a b x - generators a b y = a.val*(x-y) := by
      cases b <;> simp [generators,affine,mul_sub]
    rcases edge with f|f
    · exact ⟨a.val*q,fun x y => by rw [f,f,slope,hq,mul_assoc]⟩
    refine ⟨(a⁻¹).val*q,fun x y => ?_⟩
    rw [mul_assoc,← hq,f,f,slope,← mul_assoc,Units.inv_mul,one_mul]

theorem Path.extend_translation (v : Path (generators a)) {c δ : ℤ_[p]} {d : ℕ}
    (h : ∀ y, v.atTime v.len (chart c d y) = chart c d (y+δ)) :
    ∀ x, v.atTime v.len x = x + (p:ℤ_[p])^d*δ := by
  obtain ⟨q,hq⟩ := v.linear v.len le_rfl
  have eq := hq (chart c d 1) (chart c d 0)
  rw [h,h] at eq
  have one : q = 1 := by
    apply mul_right_cancel₀ (scale_ne p d)
    simpa [chart,mul_add,add_assoc] using eq.symm
  intro x
  have hx := hq x (chart c d 0)
  rw [one,one_mul,h] at hx
  simp only [chart,zero_add,mul_zero,add_zero] at hx
  rw [sub_eq_iff_eq_add.mp hx]
  ring

namespace Returns
variable (R : Returns a L)

abbrev Index := Σ i : Bool, Fin ((R.W i).len+1)
def V (j : R.Index) := (R.W j.1).atTime j.2
theorem metric (j : R.Index) : Isometry (R.V j) :=
  (R.W _).metric _ (Nat.le_of_lt_succ j.2.prop)

abbrev pair := normalized R.u R.β R.b

theorem expand (w : Path R.pair) (n : ℕ) (hn : n ≤ w.len) :
    ∃ v : Path (generators a),
      (∀ x, v.atTime v.len (chart R.c R.d x) = chart R.c R.d (w.atTime n x)) ∧
      ∀ i ≤ v.len, ∃ k ≤ n, ∃ j : R.Index, ∀ x,
        v.atTime i (chart R.c R.d x) = R.V j (chart R.c R.d (w.atTime k x)) := by
  induction n with
  | zero =>
    refine ⟨Path.nil _,fun x => by rw [w.start]; rfl,fun _ _ =>
      ⟨0,le_rfl,⟨false,⟨0,Nat.zero_lt_succ _⟩⟩,fun x => ?_⟩⟩
    change chart _ _ _ = (R.W false).atTime 0 _
    rw [w.start,Path.start]
  | succ n ih =>
    obtain ⟨v,hv,pre⟩ := ih (by omega)
    obtain ⟨b,step⟩ := w.step n hn
    let u := R.W b
    have idx (i) (hi : i ≤ u.len) : R.V ⟨b,⟨i,Nat.lt_succ_of_le hi⟩⟩ = u.atTime i := rfl
    rcases step with pos|neg
    · refine ⟨v.join u,fun x => ?_,fun i hi => ?_⟩
      · rw [Path.join_end,hv,pos]
        exact R.act _ _
      rcases v.join_prefix u i hi with ⟨j,hj,e⟩|⟨j,hj,e⟩
      · obtain ⟨k,hk,l,hl⟩ := pre j hj
        rw [e]
        exact ⟨k,hk.trans (Nat.le_succ _),l,hl⟩
      refine ⟨n,Nat.le_succ _,⟨b,⟨j,Nat.lt_succ_of_le hj⟩⟩,fun x => ?_⟩
      rw [e,Homeomorph.trans_apply,hv,idx j hj]
    · have inv (x) : (u.atTime u.len).symm (v.atTime v.len (chart R.c R.d x)) =
          chart R.c R.d (w.atTime (n+1) x) := by
        apply (u.atTime u.len).injective
        rw [Homeomorph.apply_symm_apply,hv,neg]
        exact (R.act _ _).symm
      refine ⟨v.join u.rev,fun x => ?_,fun i hi => ?_⟩
      · rw [Path.join_end,Path.rev_end,inv]
      rcases v.join_prefix u.rev i hi with ⟨j,hj,e⟩|⟨j,_,e⟩
      · obtain ⟨k,hk,l,hl⟩ := pre j hj
        rw [e]
        exact ⟨k,hk.trans (Nat.le_succ _),l,hl⟩
      have le := Nat.sub_le u.len j
      refine ⟨n+1,le_rfl,⟨b,⟨_,Nat.lt_succ_of_le le⟩⟩,fun x => ?_⟩
      rw [e,Homeomorph.trans_apply,idx _ le]
      change u.atTime _ ((u.atTime u.len).symm _) = _
      rw [inv]

end Returns
end ExceptionalSets
