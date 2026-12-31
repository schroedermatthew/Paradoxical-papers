import Paper7.LayerQuotientRep

/-! # Paper 7, §14.3. The standard Borel space of tagged vertices -/

noncomputable section
open Function Set MeasureTheory
namespace Paper7.Layer

variable {G I : Type} [Group G] [Countable G] {n : ℕ} [NeZero n]
    (j : I → Cyclic n × G →* G)

/-- A vertex consists of a word and the fixed representative at that level. -/
abbrev Site := {p : List I × free G // rep j p.1 p.2 = p.2}

def site (w : List I) (x : free G) : Site j := ⟨(w,rep j w x),rep_rep j w x⟩

@[simp] theorem site_word (w : List I) (x : free G) : (site j w x).val.1 = w := rfl
@[simp] theorem site_label (w : List I) (x : free G) : (site j w x).val.2 = rep j w x := rfl

@[simp] theorem site_self (v : Site j) : site j v.val.1 v.val.2 = v :=
  Subtype.ext (Prod.ext rfl v.property)

theorem site_eq (w : List I) (x y : free G) :
    site j w x = site j w y ↔ rep j w x = rep j w y :=
  ⟨fun e => congrArg (fun v : Site j => v.val.2) e,fun e => Subtype.ext (Prod.ext rfl e)⟩

def child (v : Site j) (i : I) := site j (v.val.1 ++ [i]) v.val.2

/-- Parent at cyclic displacement b. At the bottom this returns the
same vertex, and the actual incident edge is an exterior boundary edge. -/
def parent (v : Site j) (b : Cyclic n) : Site j :=
  match v.val.1.getLast? with
  | none => v
  | some i =>
    site j v.val.1.dropLast (arm j v.val.1.dropLast i b • v.val.2)

@[simp] theorem child_word (v : Site j) (i : I) :
    (child j v i).val.1 = v.val.1 ++ [i] := rfl

@[simp] theorem child_site (w : List I) (x : free G) (i : I) :
    child j (site j w x) i = site j (w ++ [i]) x :=
  (site_eq j _ _ _).mpr (rep_snoc j w i x)

@[simp] theorem parent_site (w : List I) (i : I) (x : free G) (b : Cyclic n) :
    parent j (site j (w ++ [i]) x) b =
      site j w (arm j w i b • rep j (w ++ [i]) x) := by
  simp [parent]

@[simp] theorem parent_nil (x : free G) (b : Cyclic n) :
    parent j (site j [] x) b = site j [] x := rfl

theorem measurable_site (w : List I) [MeasurableSpace (List I)] : Measurable (site j w) :=
  (measurable_const.prodMk (measurable_rep j w)).subtype_mk

end Paper7.Layer
