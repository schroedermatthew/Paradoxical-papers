import Paper6.BoardPattern
import Paper6.Isomorphism
import Paper6.Locus

/-! # Encoding precisely the free slots in the projected arrays (§7.3)

The marks and the fixed witness sequence decide which positions are
prescribed. Mask those positions with zero before numbering the finite
alphabet. A slot at a loop already has value zero in the row equations. -/

noncomputable section
namespace Paper6.Board
open Classical Function Set Topology TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F}

def Site (Γ : Type) := ℕ × Γ
instance [Countable Γ] : Countable (Site Γ) := inferInstanceAs (Countable (ℕ × Γ))
instance : MulAction Γ (Site Γ) where
  smul g t := (t.1,g*t.2)
  one_smul _ := Prod.ext rfl (one_mul _)
  mul_smul _ _ _ := Prod.ext rfl (mul_assoc _ _ _)

def width (F : Format) (t : Site Γ) := Fintype.card (Ltr F t.1)
def label (X : SubMulAction Γ P.space) (I : Rows) (x : model X I) (t : Site Γ) :=
  x.val.2.1 t.1 t.2

def active (J : ℕ → Shape Γ) (I : Rows) (r : B × Marks Γ) (t : Site Γ) : Prop :=
  pos t.1 ∈ I ∧ t.2 ∉ covered J r t.1

def forced (J : ℕ → Shape Γ) (w : ℕ → P.space) (r : B × Marks Γ) (k : ℕ) (v : Γ)
    (s : F.slot k) : Prop :=
  ∃ i, k ≤ i ∧ ∃ g ∈ marks r.2 i, P.touches (J i).B (w i) k (g⁻¹*v) s

def blank (F : Format) (k : ℕ) : Ltr F k := fun _ => ⟨0,by simp⟩

variable (J : ℕ → Shape Γ) (w : ℕ → P.space) (X : SubMulAction Γ P.space) (I : Rows)

def mask (x : model X I) (k : ℕ+) (hk : k ∈ I) (v : Γ) : Ltr F (ix k) :=
  fun s => if forced J w x.val.1 (ix k) v s then blank F (ix k) s
    else x.val.2.2 ⟨k,hk⟩ v s

def word (x : model X I) (t : Site Γ) : ℕ :=
  if h : pos t.1 ∈ I then
    (Fintype.equivFin _ (mask J w X I x (pos t.1) h t.2)).val
  else 0

theorem word_bound (x : model X I) (t : Site Γ) (h : active J I x.val.1 t) :
    word J w X I x t < width F t := by
  rw [word,dite_eq_left h.1]
  exact Fin.isLt _

theorem forced_shift (r : B × Marks Γ) (g : Γ) (k : ℕ) (v : Γ) (s : F.slot k) :
    forced J w (g • r) k (g*v) s ↔ forced J w r k v s := by
  constructor
  · rintro ⟨i,hi,a,ha,h⟩
    exact ⟨i,hi,g⁻¹*a,ha,by simpa [mul_assoc] using h⟩
  · rintro ⟨i,hi,a,ha,h⟩
    refine ⟨i,hi,g*a,?_,by simpa [mul_assoc] using h⟩
    change g⁻¹*(g*a) ∈ marks r.2 i
    simpa

theorem word_shift (g : Γ) (x : model X I) (t : Site Γ) :
    word J w X I (g • x) (g • t) = word J w X I x t := by
  rcases t with ⟨k,v⟩
  change word J w X I (g • x) (k,g*v) = _
  unfold word
  dsimp only
  split
  next h =>
    have e : mask J w X I (g • x) (pos k) h (g*v) = mask J w X I x (pos k) h v := by
      funext s
      unfold mask
      rw [show (g • x).val.1 = g • x.val.1 from rfl,forced_shift]
      have a : (g • x).val.2.2 ⟨pos k,h⟩ (g*v) = x.val.2.2 ⟨pos k,h⟩ v :=
        congrArg (x.val.2.2 ⟨pos k,h⟩) (inv_mul_cancel_left _ _)
      rw [a]
    rw [e]
  next => rfl

omit [TopologicalSpace B] in
theorem covered_shift (r : B × Marks Γ) (g : Γ) (k : ℕ) (v : Γ) :
    g*v ∈ covered J (g • r) k ↔ v ∈ covered J r k := by
  have aux (r : B × Marks Γ) (g : Γ) (v : Γ) (h : g⁻¹*v ∈ covered J r k) :
      v ∈ covered J (g • r) k := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨n,shift_protected (M := fun z : B × Marks Γ => marks z.2)
      (fun _ _ _ _ => Iff.rfl) g r k n v hn⟩
  exact ⟨fun h => by simpa using aux (g • r) g⁻¹ v (by simpa),
    fun h => aux _ _ _ (by simpa)⟩

theorem forced_open (k : ℕ) (v : Γ) (s : F.slot k) :
    IsOpen {x : model X I | forced J w x.val.1 k v s} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨i,hi,g,hg,hs⟩
  exact Filter.mem_of_superset (((M_clopen X i g).isOpen.preimage
    (forget X I).continuous).mem_nhds hg) fun _ e => ⟨i,hi,g,e,hs⟩

theorem active_closed (t : Site Γ) :
    IsClosed {x : model X I | active J I x.val.1 t} := by
  by_cases h : pos t.1 ∈ I
  · simp only [active,h,true_and]
    apply IsOpen.isClosed_compl (s := {x : model X I | t.2 ∈ covered J x.val.1 t.1})
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨n,i,ki,hi,g,hg,hv⟩ := mem_iUnion.mp hx
    exact Filter.mem_of_superset (((M_clopen X i g).isOpen.preimage
      (forget X I).continuous).mem_nhds hg) fun _ e => mem_iUnion.mpr ⟨n,i,ki,hi,g,e,hv⟩
  simp [active,h]

theorem word_meas [MeasurableSpace (model X I)] [BorelSpace (model X I)] (t : Site Γ) :
    Measurable (fun x => word J w X I x t) := by
  unfold word
  by_cases h : pos t.1 ∈ I
  · simp only [dite_eq_left h]
    refine (measurable_of_countable (fun a : Ltr F t.1 => (Fintype.equivFin _ a).val)).comp
      (show Measurable (fun x => mask J w X I x (pos t.1) h t.2) from ?_)
    refine Measurable.of_eval fun s => Measurable.ite
      (forced_open J w X I _ _ s).measurableSet measurable_const ?_
    have u : Continuous (fun x : model X I => x.val.2.2 ⟨pos t.1,h⟩ t.2) :=
      (Track.read _).comp ((continuous_apply _).comp continuous_subtypeVal.snd.snd)
    exact ((continuous_apply s).comp u).measurable
  simp only [dite_eq_right h]
  exact measurable_const

end Paper6.Board
