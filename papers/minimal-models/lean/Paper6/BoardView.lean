import Paper6.Board
import Paper6.UniqueLifts

/-! # The actual projections (§7.2)

For any invariant stage, including the limit, use the images of the
same arrays. No choice of omitted flows is involved in these maps. -/

noncomputable section
namespace Paper6.Board
open Classical Set Function Topology TopologicalSpace

def pos (k : ℕ) : ℕ+ := ⟨k+1,Nat.succ_pos _⟩
def ix (k : ℕ+) : ℕ := k.val - 1
@[simp] theorem ix_pos (k : ℕ) : ix (pos k) = k := rfl
@[simp] theorem pos_ix (k : ℕ+) : pos (ix k) = k :=
  Subtype.ext (Nat.sub_add_cancel k.property)

abbrev View (Γ B : Type) (F : Format) (I : Rows) :=
  (B × Marks Γ) × Labels Γ × (∀ k : I, Track Γ (Ltr F (ix k.val)))

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F} (X : SubMulAction Γ P.space)

def view (I : Rows) (x : X) : View Γ B F I :=
  (x.val.val.1,x.val.val.2.1,fun k => x.val.val.2.2 (ix k.val))

theorem view_cont (I : Rows) : Continuous (view X I) := by
  have h : Continuous (fun x : X => x.val.val) := continuous_subtypeVal.comp continuous_subtypeVal
  exact h.fst.prodMk (h.snd.fst.prodMk (continuous_pi fun k =>
    (continuous_apply (ix k.val)).comp h.snd.snd))

def model (I : Rows) : SubMulAction Γ (View Γ B F I) where
  carrier := range (view X I)
  smul_mem' := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨g • x,rfl⟩

def marked : SubMulAction Γ (B × Marks Γ) where
  carrier := range (fun x : X => x.val.val.1)
  smul_mem' := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨g • x,rfl⟩

instance [CompactSpace X] (I : Rows) : CompactSpace (model X I) :=
  isCompact_iff_compactSpace.mp (isCompact_range (view_cont X I))

instance [CompactSpace X] : CompactSpace (marked X) :=
  isCompact_iff_compactSpace.mp (isCompact_range ((view_cont X ∅).fst))

def project (I : Rows) : C(X,model X I) :=
  ⟨fun x => ⟨view X I x,x,rfl⟩,(view_cont X I).subtype_mk _⟩

theorem onto (I : Rows) : Surjective (project X I) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

theorem project_eq (I : Rows) (x y : X) :
    project X I x = project X I y ↔
      x.val.val.1 = y.val.val.1 ∧ x.val.val.2.1 = y.val.val.2.1 ∧
        ∀ k ∈ I, x.val.val.2.2 (ix k) = y.val.val.2.2 (ix k) := by
  constructor
  · intro e
    obtain ⟨b,h⟩ := Prod.mk.inj (congrArg Subtype.val e)
    obtain ⟨l,f⟩ := Prod.mk.inj h
    exact ⟨b,l,fun k hk => congrFun f ⟨k,hk⟩⟩
  · rintro ⟨b,l,f⟩
    exact Subtype.ext (Prod.ext b (Prod.ext l (funext fun k => f k.val k.property)))

def family : Diagram X (fun I => ↥(model X I)) where
  q := project X
  onto := onto X
  ker := by
    intro I x y
    simp only [project_eq]
    constructor
    · rintro ⟨b,l,f⟩
      exact ⟨⟨b,l,by simp⟩,fun k hk => ⟨b,l,by simpa using f k hk⟩⟩
    · rintro ⟨⟨b,l,_⟩,f⟩
      exact ⟨b,l,fun k hk => (f k hk).2.2 k rfl⟩

def toMarked : C(X,marked X) :=
  ⟨fun x => ⟨x.val.val.1,x,rfl⟩,(view_cont X ∅).fst.subtype_mk _⟩

theorem toMarked_onto : Surjective (toMarked X) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

theorem first_mem (I : Rows) (x : model X I) : x.val.1 ∈ marked X := by
  obtain ⟨a,rfl⟩ := onto X I x
  exact ⟨a,rfl⟩

def forget (I : Rows) : C(model X I,marked X) :=
  ⟨fun x => ⟨x.val.1,first_mem X I x⟩,
    continuous_subtypeVal.fst.subtype_mk _⟩

def baseMap : C(marked X,B) := ⟨fun x => x.val.1,continuous_subtypeVal.fst⟩
def M (x : marked X) := marks x.val.2

theorem M_clopen (k : ℕ) (v : Γ) : IsClopen {x | v ∈ M X x k} :=
  (isClopen_discrete ({true} : Set Bool)).preimage
    ((Track.read v).comp ((continuous_apply k).comp continuous_subtypeVal.snd))

theorem M_shift (g : Γ) (x : marked X) (k : ℕ) (v : Γ) :
    v ∈ M X (g • x) k ↔ g⁻¹*v ∈ M X x k := Iff.rfl

theorem project_shift (I : Rows) (g : Γ) (x : X) :
    (family X).q I (g • x) = g • (family X).q I x := rfl

theorem pi_project (I : Rows) (x : X) : forget X I ((family X).q I x) = toMarked X x := rfl

theorem pi_shift (I : Rows) (g : Γ) (x : model X I) :
    forget X I (g • x) = g • forget X I x := rfl

end Paper6.Board
