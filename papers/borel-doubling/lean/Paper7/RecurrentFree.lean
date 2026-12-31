import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Paper7.RecurrentHeight
import Paper7.RecurrentRanks

/-! # Paper 7 §§6.2–6.3. The free part is a dense invariant Gδ

For the existence claim we may work one word at a time. To rule out
a given stabilizer in an arbitrary cylinder, take a late stage and set
a fresh bit differently at the two relevant vertices. Extend that stage
to the inverse limit. Baire category then rules out every nonidentity
word simultaneously. No choices by players are needed for this claim.
-/

noncomputable section
open Function Set Classical TopologicalSpace
namespace Paper7.Recurrent
variable {n j : ℕ}

/-- Bits on the newest level are unrestricted, including at vertices
receiving a compulsory target. Any function of the vertex may be used. -/
def writeBit (x : Raw) (j : ℕ) (b : Γ → Bool) : Raw := fun a =>
  {x a with bit := if a.2 = j then b a.1 else (x a).bit}

theorem write_old (x : Raw) (j : ℕ) (b : Γ → Bool) (v : Γ) {i : ℕ} (lt : i < j) :
    writeBit x j b (v,i) = x (v,i) := by
  simp [writeBit,lt.ne]

theorem write_legal {x : Raw} (h : Through n (plan n) (j+1) x) (b : Γ → Bool) :
    Through n (plan n) (j+1) (writeBit x j b) := by
  intro i hi
  have prev := h i hi
  refine ⟨fun v => ?_,prev.valid,prev.sep,prev.linked,?_⟩
  · simpa only [counts,writeBit] using prev.sizes v
  · intro v pos inc a ha
    rw [write_old _ _ _ _ ((older n i a ha).1.trans_le (Nat.le_of_lt_succ hi))]
    exact prev.landing v pos inc a ha

theorem with_bits (hn : 2 ≤ n) (x : Z n) (j : ℕ) (b : Γ → Bool) :
    ∃ y : Z n, Agrees j (plan n j).start y.val x.val ∧
      ∀ w : Word, Before (plan n (j+1)).start w →
        (y.val (FreeGroup.mk w,j)).bit = b (FreeGroup.mk w) := by
  have hx : Through n (plan n) (j+1) x.val := fun i _ => x.property i
  obtain ⟨y,eq⟩ := extend_all hn (write_legal hx b)
  refine ⟨y,?_,?_⟩
  · intro w hw i hi
    have h : Before (plan n (j+1)).start w := fun a ha =>
      (hw a ha).trans (start_strict n (Nat.lt_succ_self j))
    exact (eq _ h i (by omega)).trans (write_old _ _ _ _ hi)
  · intro w hw
    rw [eq _ hw j (by omega)]
    simp [writeBit]

theorem finite_avoid (hn : 2 ≤ n) (g : Γ) (ng : g ≠ 1) (x : Z n)
    (I : Finset (Γ × ℕ)) :
    ∃ y : Z n, (∀ a ∈ I, y.val a = x.val a) ∧ g • y ≠ y := by
  let f := fun a : Γ × ℕ => ((a.1.toWord,a.2),x.val a)
  let q := I.image f
  obtain ⟨k,hk⟩ := eventually_fits (n := n) q
  let j := k + (g⁻¹).toWord.toFinset.sup Prod.fst
  have bound : Before (plan n (j+1)).start (g⁻¹).toWord := by
    intro a ha
    have h : a.1 ≤ (g⁻¹).toWord.toFinset.sup Prod.fst :=
      Finset.le_sup (List.mem_toFinset.mpr ha)
    have le : j+1 ≤ (plan n (j+1)).start := (start_strict n).id_le _
    unfold j at *
    omega
  obtain ⟨y,eq,bit⟩ := with_bits hn x j (fun v => decide (v = 1))
  refine ⟨y,?_,?_⟩
  · intro a ha
    have aok := hk j (Nat.le_add_right _ _) (f a) (Finset.mem_image_of_mem f ha)
    simpa only [FreeGroup.mk_toWord] using eq a.1.toWord aok.2 a.2 aok.1
  · intro h
    have a := bit (g⁻¹).toWord bound
    have b := bit [] (by simp [Before])
    have c : (y.val (g⁻¹,j)).bit = (y.val (1,j)).bit := by
      simpa only [shift,mul_one] using congrArg (fun z : Z n => (z.val (1,j)).bit) h
    simp only [FreeGroup.mk_toWord] at a
    rw [← FreeGroup.one_eq_mk] at b
    rw [a,b] at c
    simp [ng] at c

def freePart (n : ℕ) := {x : Z n | ∀ g : Γ, g ≠ 1 → g • x ≠ x}
abbrev Y (n : ℕ) := ↥(freePart n)

theorem free_inter (n : ℕ) : freePart n =
    ⋂ g : {g : Γ // g ≠ 1}, {x : Z n | g.val • x ≠ x} := by
  ext x
  exact ⟨fun h => mem_iInter.mpr fun g => h _ g.property,
    fun h g ng => mem_iInter.mp h ⟨g,ng⟩⟩

theorem moved_open (g : Γ) : IsOpen {x : Z n | g • x ≠ x} :=
  (isClosed_eq (continuous_const_smul g) continuous_id).isOpen_compl

theorem free_gdelta (n : ℕ) : IsGδ (freePart n) := by
  rw [free_inter]
  exact IsGδ.iInter_of_isOpen fun g => moved_open _

theorem free_dense (hn : 2 ≤ n) : Dense (freePart n) := by
  rw [free_inter]
  refine dense_iInter_of_isOpen (fun g => moved_open _) fun g => ?_
  rw [dense_iff_inter_open]
  rintro O op ⟨x,hx⟩
  obtain ⟨U,ou,rfl⟩ := isOpen_induced_iff.mp op
  obtain ⟨I,u,hu,sub⟩ := (isOpen_pi_iff.mp ou) _ hx
  obtain ⟨y,a,b⟩ := finite_avoid hn g.val g.property x I
  refine ⟨y,sub ?_,b⟩
  intro i hi
  change y.val i ∈ u i
  rw [a i hi]
  exact (hu i hi).2

theorem free_nonempty (hn : 2 ≤ n) : Nonempty (Y n) := by
  let : Nonempty (Z n) := nonempty hn
  exact (free_dense hn).nonempty.to_subtype

theorem free_invariant (g : Γ) {x : Z n} (hx : x ∈ freePart n) : g • x ∈ freePart n := by
  intro h ne e
  apply hx (g⁻¹ * h * g)
  · intro eq
    apply ne
    have a := congrArg (fun z : Γ => g * z * g⁻¹) eq
    simpa [← mul_assoc] using a
  · rw [mul_smul,mul_smul,e,inv_smul_smul]

instance : MulAction Γ (Y n) where
  smul g x := ⟨g • x.val,free_invariant g x.property⟩
  one_smul x := Subtype.ext (one_smul Γ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

instance : ContinuousConstSMul Γ (Y n) where
  continuous_const_smul g := ((continuous_const_smul g).comp
    (show Continuous (fun x : Y n => x.val) from continuous_subtypeVal)).subtype_mk _

theorem free (g : Γ) (ne : g ≠ 1) (x : Y n) : g • x ≠ x :=
  fun e => x.property g ne (congrArg Subtype.val e)

end Paper7.Recurrent
