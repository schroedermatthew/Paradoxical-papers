import Paper7.OrderAttached
import Paper7.OrderSeed

/-!
# Paper 7, §10.1. Splicing the finite traversals along the site rays

The first entry is the site and the last entry is at most one step away.
A boundary crossing costs at most r+1. Lexicographic increase in site height
and list position rules out infinite predecessor chains.
-/

noncomputable section
open Classical Function Set
namespace Paper7.Ordering
open Pairing Cells

variable {X I : Type} [MeasurableSpace X] {R : X → X → Prop} {r : ℕ}

namespace Sites
variable [Fintype I] (A : Sites I X R r) (hs : ∀ x, ¬ A.tall x)

def arrange (S : Pool I) : List (List I) :=
  if h : ∃ l : List (List I), l.toFinset = S ∧ Attached Child [] l then h.choose else []

def line (x) := arrange (A.pool hs x)
def pos (x) := (A.line hs (A.top x)).idxOf (A.word x)

theorem spec (x) :
    (A.line hs x).toFinset = A.pool hs x ∧ Attached Child [] (A.line hs x) := by
  have h := A.pool_order hs x
  rw [line,arrange,dite_eq_left h]
  exact h.choose_spec

theorem mem_line {x w} : w ∈ A.line hs x ↔ A.valid x w := by
  rw [← List.mem_toFinset, (A.spec hs x).1,pool,Set.Finite.mem_toFinset]
  rfl

theorem pos_lt (x) : A.pos hs x < (A.line hs (A.top x)).length :=
  List.idxOf_lt_length_iff.mpr ((A.mem_line hs).mpr (A.here x))

theorem entry (x) : (A.line hs (A.top x))[A.pos hs x]'(A.pos_lt hs x) = A.word x :=
  List.getElem_idxOf (A.pos_lt hs x)

theorem coordinates {x y} (ht : A.top x = A.top y) (hp : A.pos hs x = A.pos hs y) :
    x = y := by
  have hw := A.entry hs x
  simp only [ht,hp] at hw
  have e := (A.entry hs y).symm.trans hw
  calc
    x = read A.g (A.top x) (A.word x) := (A.route_read _ _).symm
    _ = read A.g (A.top y) (A.word y) := by rw [ht,e]
    _ = y := A.route_read _ _

def Inside (x) := A.pos hs x + 1 < (A.line hs (A.top x)).length

def after (x) := (A.line hs (A.top x)).getD (A.pos hs x+1) []

def splice (x) :=
  if A.Inside hs x then read A.g (A.top x) (A.after hs x) else A.next (A.top x)

theorem move_inside (x) (h : A.Inside hs x) :
    A.top (A.splice hs x) = A.top x ∧ A.pos hs (A.splice hs x) = A.pos hs x + 1 := by
  have hm : A.after hs x ∈ A.line hs (A.top x) := by
    rw [after,List.getD_eq_getElem _ _ h]
    exact List.getElem_mem _
  obtain ⟨ht,hw⟩ := A.recover _ (A.top_root x) _ ((A.mem_line hs).mp hm)
  rw [splice,ite_eq_left h]
  refine ⟨ht,?_⟩
  unfold pos
  rw [ht,hw,after,List.getD_eq_getElem _ _ h]
  exact (A.spec hs _).2.unique.idxOf_getElem _ _

theorem move_end (x) (h : ¬ A.Inside hs x) :
    A.top (A.splice hs x) = A.next (A.top x) ∧ A.pos hs (A.splice hs x) = 0 := by
  let z := A.next (A.top x)
  have hz : z ∈ A.root := A.maps (A.top_root x)
  have he : A.top z = z ∧ A.word z = [] := A.recover z hz [] trivial
  obtain ⟨l,hl⟩ := List.head?_eq_some_iff.mp (A.spec hs z).2.start
  rw [splice,ite_eq_right h]
  refine ⟨he.1,?_⟩
  change (A.line hs (A.top z)).idxOf (A.word z) = 0
  rw [he.1,he.2,hl,List.idxOf_cons_self]

theorem splice_inj : Injective (A.splice hs) := by
  intro x y e
  have ht := congrArg A.top e
  have hp := congrArg (A.pos hs) e
  by_cases hx : A.Inside hs x
  · obtain ⟨tx,px⟩ := A.move_inside hs x hx
    by_cases hy : A.Inside hs y
    · obtain ⟨ty,py⟩ := A.move_inside hs y hy
      exact A.coordinates hs (tx.symm.trans (ht.trans ty)) (by omega)
    · have := (A.move_end hs y hy).2
      omega
  · obtain ⟨tx,px⟩ := A.move_end hs x hx
    by_cases hy : A.Inside hs y
    · have := (A.move_inside hs y hy).2
      omega
    obtain ⟨ty,_⟩ := A.move_end hs y hy
    have he := A.inj (A.top_root x) (A.top_root y) (tx.symm.trans (ht.trans ty))
    have h₁ := A.pos_lt hs x
    have h₂ := A.pos_lt hs y
    unfold Inside at hx hy
    rw [he] at hx h₁
    exact A.coordinates hs he (by omega)

theorem splice_borel : Measurable (A.splice hs) := by
  have hline : BorelChoice (fun x => A.line hs (A.top x)) :=
    ((A.pool_borel hs).pre A.top_borel).comp arrange
  have hpos : BorelChoice (A.pos hs) :=
    (hline.prod A.words).comp fun p => p.1.idxOf p.2
  have ha : BorelChoice (A.after hs) :=
    (hline.prod hpos).comp fun p => p.1.getD (p.2+1) []
  have h : MeasurableSet {x | A.Inside hs x} := by
    have hb := (hline.prod hpos).comp (fun p => decide (p.2+1 < p.1.length)) true
    simpa only [comp_apply,decide_eq_true_eq,Inside] using hb
  exact Measurable.ite h (measurable_switch ha (fun w x => read A.g (A.top x) w)
    (fun w => (read_measurable _ A.inverse w).comp A.top_borel)) (A.regular.comp A.top_borel)

theorem splice_step (x) : Steps R (max 3 (r+1)) x (A.splice hs x) := by
  have e : read A.g (A.top x) (A.word x) = x := A.route_read _ _
  have hl := (A.spec hs (A.top x)).2
  rw [splice]
  split
  · rename_i h
    have jump := hl.chain.getElem (A.pos hs x) h
    rw [A.entry hs x] at jump
    have step := read_steps A.g A.short jump (A.top x)
    rw [e] at step
    rw [after,List.getD_eq_getElem _ _ h]
    exact step.weaken (by omega)
  · rename_i h
    have hm : A.word x ∈ (A.line hs (A.top x)).getLast? := by
      have hh := A.pos_lt hs x
      unfold Inside at h
      rw [List.getLast?_eq_getElem?,show (A.line hs (A.top x)).length-1 = A.pos hs x by omega,
        List.getElem?_eq_getElem hh,A.entry]
      exact rfl
    have step := read_steps A.g A.short (hl.finish _ hm) (A.top x)
    rw [e,read] at step
    exact step.join (A.bound _ (A.top_root x)) (by omega)

theorem splice_finite (x) : ∃ j : ℕ, x ∉ range (A.splice hs)^[j+1] := by
  let key := fun y => (A.height (A.top y), A.pos hs y)
  have rise (y) : Prod.Lex (· < ·) (· < ·) (key y) (key (A.splice hs y)) := by
    unfold key
    by_cases h : A.Inside hs y
    · obtain ⟨ht,hp⟩ := A.move_inside hs y h
      rw [ht,hp]
      exact Prod.Lex.right _ (Nat.lt_succ_self _)
    · rw [(A.move_end hs y h).1]
      exact Prod.Lex.left _ _ (A.rise _ (A.top_root y))
  induction x using WellFounded.induction ((Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf).onFun
    (f := key)) with
  | h x ih =>
    by_cases he : x ∈ range (A.splice hs)
    · obtain ⟨y,rfl⟩ := he
      obtain ⟨j,hj⟩ := ih y (rise y)
      refine ⟨j+1,?_⟩
      rintro ⟨z,hz⟩
      rw [iterate_succ_apply'] at hz
      exact hj ⟨z,A.splice_inj hs hz⟩
    · exact ⟨0,he⟩

end Sites

/-- §10.1, (1) implies (2), including the displacement estimate. -/
theorem rays_of_omissions {G : Type} [Group G] [MulAction G X]
    [StandardBorelSpace X] [Fintype I] (s : I → G)
    (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x))
    (hr : 1 ≤ r) (f : X → X) (hf : Measurable f) (hi : Injective f)
    (hb : ∀ x, Steps (Generator s) r x (f x))
    (ho : ∀ x, ∃ g : G, g • x ∉ range f) :
    Nonempty (Lists.Rays (Steps (Generator s (X := X)) (max 3 (r+1)))) := by
  obtain ⟨A⟩ := sites_of_omissions s hgen hg f hf hi hb ho
  obtain ⟨B,hs⟩ := A.enlarge hr
  exact Lists.from_finite_past (B.splice_borel hs) (B.splice_inj hs)
    (B.splice_step hs) (B.splice_finite hs)

end Paper7.Ordering
