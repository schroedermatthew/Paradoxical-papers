import Paper6.LiftActualUpdate

/-! # Packing the completed arrows and the fixed fields (§7.1) -/

noncomputable section
namespace Paper6.Lift.Copies
open Classical Finset Paper5.Exterior Paper5.Reduction Paper6.Flow Paper6.Board

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {k m n ℓ h q : ℕ} {d : Basis Γ m} {A : Graph Γ X n ℓ}
  {S : Finset Γ} {D : Proper S} {hs : d.S ⊆ S} {ha : ∀ s ∈ A.T, s⁻¹ ∈ S}
  (u : Bool → PreRow A d (k+1) q)
  (count : ∀ b, (u b).Counts D hs ha h) (big : q + 1 + h + ℓ + 2 ≤ n - ℓ - h)
  (a : Bool → Fin (k+1) → X → Γ → Fin n → ℤ)

def Solves (count : ∀ b, (u b).Counts D hs ha h)
    (big : q + 1 + h + ℓ + 2 ≤ n - ℓ - h)
    (a : Bool → Fin (k+1) → X → Γ → Fin n → ℤ) : Prop :=
  ∀ b i x, ((u b).prescription (count b) big i).Solves x (a b i x)

variable (ok : Solves u count big a)

def slotValue (x : X) (v : Γ) (s : (format m n).slot k) : ℤ :=
  Sum.elim (fun j => (u s.1).f s.2.1 j (v⁻¹ • x)) (a s.1 s.2.1 x v) s.2.2

include ok in
theorem slotRange (x : X) (v : Γ) (s : (format m n).slot k) :
    slotValue u a x v s ∈ Set.Icc (-((format m n).C k : ℤ)) ((format m n).C k : ℤ) := by
  change slotValue u a x v s ∈ Set.Icc (-(↑(1:ℕ) : ℤ)) (↑(1:ℕ) : ℤ)
  rw [Nat.cast_one,Set.mem_Icc,← abs_le]
  rcases s with ⟨b,i,j|t⟩
  · exact (u b).boundF i j _
  exact (ok b i x).1 v t

def pack (ok : Solves u count big a) (x : X) : Row Γ m n k :=
  fun v s => ⟨slotValue u a x v s,slotRange u count big a ok x v s⟩

theorem pack_eqv (e : ∀ b i x g v t, a b i (g • x) (g*v) t = a b i x v t)
    (g : Γ) (x : X) :
    pack u count big a ok (g • x) = g • pack u count big a ok x := by
  funext v s
  apply Subtype.ext
  change slotValue u a (g • x) v s = slotValue u a x (g⁻¹*v) s
  rcases s with ⟨b,i,j|t⟩
  · simp [slotValue,mul_smul]
  simpa [slotValue] using e b i x g (g⁻¹*v) t

theorem pack_allowed (p : ∀ b, (u b).p = target q b)
    (x : X) (b : Bool) (i : Fin (k+1)) :
    allowed A d q k b i (x,pack u count big a ok x) := by
  let r := pack u count big a ok x
  have ff (j) : fixed k b i j (x,r) = (u b).f i j x := by
    change (u b).f i j ((1:Γ)⁻¹ • x) = _
    rw [inv_one,one_smul]
  have fb (j) : fixed k b (prev (k+1) i) j (d.pos j • (x,r)) =
      (u b).f (prev (k+1) i) j (d.pos j • x) := by
    change (u b).f _ _ (((d.pos j)⁻¹ * 1)⁻¹ • x) = _
    rw [mul_one,inv_inv]
  have ar (t) : arrow k b i t (x,r) = a b i x 1 t := rfl
  have src (e : A.Candidate) :
      arrow k b i e.1 ((rowGraph A k).source e (x,r)) = a b i x e.2.val e.1 := by
    change a b i x (e.2.val⁻¹⁻¹ * 1) _ = _
    rw [inv_inv,mul_one]
  have inc : (rowGraph A k).incoming (x,r) = A.incoming x := rfl
  constructor
  · change layerDiv (rowGraph A k) d.pos (fixed k b) (arrow k b) i (x,r) = _
    simp only [layerDiv,Graph.div,ff,fb,ar,inc]
    have bal := (ok b i x).2.2 1
    simp only [PreRow.prescription,PreRow.fixedDiv,
      inv_one,one_smul,one_mul] at bal
    refine Eq.trans ?_ (bal.trans (p b))
    congr 2
    exact sum_congr rfl fun e _ => src e
  intro t ht
  have no : t ∉ A.available (u b).P ((1:Γ)⁻¹ • x) := by
    simp [Graph.available,ht]
  have old := (ok b i x).2.1 1 t no
  rw [inv_one,one_smul] at old
  exact old.trans ((u b).loops i t x ht)

theorem pack_legal (p : ∀ b, (u b).p = target q b)
    (e : ∀ b i x g v t, a b i (g • x) (g*v) t = a b i x v t)
    (x : X) : legal A d q x k (pack u count big a ok x) := by
  intro g b i
  change allowed A d q k b i (g • x,g • pack u count big a ok x)
  rw [← pack_eqv u count big a ok e]
  exact pack_allowed u count big a ok p _ _ _

def old (s : (format m n).slot k) (x : X) : ℤ :=
  Sum.elim (fun j => (u s.1).f s.2.1 j x) (fun t => (u s.1).a s.2.1 t x) s.2.2

def Keeps (x : X) (r : Row Γ m n k) : Prop :=
  ∀ v (s : (format m n).slot k),
    v ∈ sitesOf (u s.1).P x ∨ endpoint A d x k v s ∈ sitesOf (u s.1).P x →
    (r v s).val = old u s (v⁻¹ • x)

theorem pack_keeps (x : X) : Keeps u x (pack u count big a ok x) := by
  rintro v ⟨b,i,j|t⟩ h
  · rfl
  refine (ok b i x).2.1 v t ?_
  intro he
  obtain ⟨_,out,_,dst⟩ := mem_filter.mp he
  rcases h with hv|hw
  · exact out hv
  change (A.endAt x v t)⁻¹ • x ∈ (u b).P at hw
  exact dst (by simpa [Graph.endAt,mul_smul] using hw)

variable [ContinuousConstSMul Γ X] [MeasurableSpace X] [BorelSpace X]

theorem pack_measurable [Countable Γ] [MeasurableSpace (Row Γ m n k)]
    [BorelSpace (Row Γ m n k)] (mu : ∀ b, (u b).BorelInput) (ma : ∀ b i, Measurable (a b i)) :
    Measurable (pack u count big a ok) := by
  let F : (Γ → Ltr (format m n) k) → Row Γ m n k := fun r => r
  have h : Continuous F := continuous_id
  refine h.measurable.comp (f := fun x v => pack u count big a ok x v) ?_
  refine Measurable.of_eval fun v => Measurable.of_eval fun s => ?_
  apply Measurable.subtype_mk
  rcases s with ⟨b,i,j|t⟩
  · exact ((mu b).fixed i j).comp (continuous_const_smul v⁻¹).measurable
  exact (measurable_pi_apply t).comp ((measurable_pi_apply v).comp (ma b i))

end Paper6.Lift.Copies
