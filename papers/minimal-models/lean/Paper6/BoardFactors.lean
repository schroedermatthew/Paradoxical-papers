import Paper6.BoardLocus
import Paper5.ChargeAuxiliary

/-! # The restricted action in §7.2 and the larger fiber product in §11 -/

namespace Paper6.Board
open Set Paper5 Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F} {J : ℕ → Shape Γ} {w : ℕ → P.space}
  {S : Finset Γ} {D : Proper S} {E : ℕ → Set B} {X : SubMulAction Γ P.space}

/-- §7.2. On restricting to H, any invariant probability on a limit
space would push to an invariant probability on the base B. -/
theorem no_subgroup_probability [ContinuousConstSMul Γ B] (H : Subgroup Γ)
    (noH : ¬HasInvariantProbability H B) (X : SubMulAction Γ P.space) :
    ¬HasInvariantProbability H X ∧ ¬HasInvariantProbability H (marked X) ∧
      ∀ I, ¬HasInvariantProbability H (model X I) := by
  let _ : ContinuousConstSMul H B := ⟨fun h => continuous_const_smul h.val⟩
  have none : ¬HasInvariantProbability H (marked X) :=
    fun h => noH (h.push (baseMap X) fun _ _ => rfl)
  exact ⟨fun h => noH (h.push ((baseMap X).comp (toMarked X)) fun _ _ => rfl),none,
    fun I h => noH (h.push ((baseMap X).comp (forget X I)) fun _ _ => rfl)⟩

/-- §11. Keeping the marked point fixed, choose any two label arrays
respecting the prescriptions. Every such pair occurs over R. -/
theorem Limit.label_pair (h : Limit D J E w X) (I K : Rows) (x : X) (c d : Labels Γ)
    (hc : ∀ k v, v ∈ covered J x.val.val.1 k → c k v = x.val.val.2.1 k v)
    (hd : ∀ k v, v ∈ covered J x.val.val.1 k → d k v = x.val.val.2.1 k v) :
    ∃ a : model X I, ∃ b : model X K,
      forget X I a = toMarked X x ∧ forget X K b = toMarked X x ∧
      a.val.2.1 = c ∧ b.val.2.1 = d := by
  obtain ⟨y,hy⟩ := h.put x c _ hc (h.row x)
  obtain ⟨z,hz⟩ := h.put x d _ hd (h.row x)
  exact ⟨project X I y,project X K z,Subtype.ext (congrArg Prod.fst hy),
    Subtype.ext (congrArg Prod.fst hz),congrArg (fun p => p.2.1) hy,
    congrArg (fun p => p.2.1) hz⟩

/-- §11. A pair above the same marked point can have two different
label arrays. No point with the union of the rows projects to that pair. -/
theorem Limit.independent_labels [CompactSpace X] [T2Space B] (h : Limit D J E w X) (I K : Rows)
    (r : marked X) (k : ℕ) (v : Γ) (hv : v ∉ covered J r.val k) :
    ∃ a : model X I, ∃ b : model X K,
      forget X I a = r ∧ forget X K b = r ∧ a.val.2.1 ≠ b.val.2.1 ∧
      ¬∃ z : model X (I ∪ K), (family X).drop subset_union_left z = a ∧
        (family X).drop subset_union_right z = b := by
  obtain ⟨a,b,ha,hb,ne⟩ := h.change_label ∅ r k v hv
  obtain ⟨x,rfl⟩ := onto X ∅ a
  obtain ⟨y,rfl⟩ := onto X ∅ b
  have diff : x.val.val.2.1 ≠ y.val.val.2.1 := by
    intro eq
    exact ne ((project_eq X ∅ x y).mpr
      ⟨congrArg Subtype.val (ha.trans hb.symm),eq,by simp⟩)
  refine ⟨project X I x,project X K y,ha,hb,diff,?_⟩
  rintro ⟨z,left,right⟩
  obtain ⟨u,rfl⟩ := onto X (I ∪ K) z
  rw [show project X (I ∪ K) u = (family X).q (I ∪ K) u from rfl,
      Diagram.drop_q] at left right
  exact diff (((project_eq X I u x).mp left).2.1.symm.trans ((project_eq X K u y).mp right).2.1)

end Paper6.Board
