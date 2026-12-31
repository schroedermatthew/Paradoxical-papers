import Paper9.AFLevelsSheets

/-! §4.3. A finite clopen tower presentation of the intrinsic
tower relation. The level maps extend to ambient homeomorphisms.
Every level has a unique index and every pair in the relation is
obtained by applying two level maps to the same base point. -/

open Set TopologicalSpace
namespace Paper9
variable {X : Type} [TopologicalSpace X] {R : X → X → Prop}

namespace AF

/-- Towers indexed by a finite set A, with heights given by the
cardinalities of the subsets rows a of a finite index set I.
The distinguished row is the base in each tower. -/
structure Levels (R : X → X → Prop) where
  A : Type
  I : Type
  finiteBases : Finite A
  finiteRows : Finite I
  base : A → Set X
  rows : A → Set I
  root : I
  w : A → I → X ≃ₜ X
  nonempty : ∀ a, (base a).Nonempty
  clopen : ∀ a, IsClopen (base a)
  first : ∀ a, root ∈ rows a
  identity : ∀ a, w a root = Homeomorph.refl X
  level_clopen : ∀ a, ∀ i ∈ rows a, IsClopen (w a i '' base a)
  partition : ∀ x, ∃! p : A × I, p.2 ∈ rows p.1 ∧ x ∈ w p.1 p.2 '' base p.1
  classes : ∀ x y, R x y ↔ ∃ a, ∃ z ∈ base a, ∃ i ∈ rows a, ∃ j ∈ rows a,
    w a i z = x ∧ w a j z = y

variable [T2Space X] [CompactSpace X]

/-- Split the transversal by which sheets a class visits.
The resulting finite patterns index the towers. -/
theorem Sheets.levels (s : Sheets R) (t : AFTower R) : Nonempty (Levels R) := by
  let : Finite s.I := s.finite
  choose f idf mv go using s.moves t
  let M := s.C s.root
  let key := pattern fun i => sat R (s.C i)
  let A := key '' M
  let B (a : A) := M ∩ {z | key z = a.val}
  have ne (a : A) : (B a).Nonempty := by
    obtain ⟨x,hx,e⟩ := a.property
    exact ⟨x,hx,e⟩
  have cl (a : A) : IsClopen (B a) :=
    s.mark.cl.inter (pattern_cl (C := fun i => sat R (s.C i))
      (fun i => sat_cl t (s.cl i)) a.val)
  have visit {a : A} {z : X} (hz : z ∈ B a) {i : s.I} (hi : i ∈ a.val) :
      f i z ∈ s.C i := by
    have e : key z = a.val := hz.2
    exact go i z hz.1 (show i ∈ key z by rw [e]; exact hi)
  have reach (a : A) (z) (hz : z ∈ B a) (x) (e : R z x) :
      ∃ i ∈ a.val, f i z = x := by
    obtain ⟨i,hi⟩ := s.cover x
    have k : key z = a.val := hz.2
    have j : i ∈ a.val := k ▸ (show i ∈ key z from ⟨x,hi,e⟩)
    exact ⟨i,j,s.thin i (visit hz j) hi (t.equiv.trans (t.equiv.symm (mv i z)) e)⟩
  refine ⟨⟨A,s.I,inferInstance,s.finite,B,Subtype.val,s.root,fun _ i => f i,
    ne,cl,?_,fun _ => idf _ rfl,?_,?_,?_⟩⟩
  · intro a
    obtain ⟨z,hz⟩ := ne a
    have e : key z = a.val := hz.2
    exact e ▸ (show s.root ∈ key z from sat_self t hz.1)
  · intro a i _
    exact ⟨(f i).isClosedMap _ (cl a).1,(f i).isOpenMap _ (cl a).2⟩
  · intro x
    obtain ⟨z,hz,e⟩ := s.mark.hit x
    let a : A := ⟨key z,mem_image_of_mem key hz⟩
    have za : z ∈ B a := ⟨hz,rfl⟩
    obtain ⟨i,hi,u⟩ := reach a z za x (t.equiv.symm e)
    refine ⟨(a,i),⟨hi,z,za,u⟩,?_⟩
    rintro ⟨b,j⟩ ⟨hj,y,yb,ey⟩
    change f j y = x at ey
    have yz : R y z := t.equiv.trans (show R y x from ey ▸ mv j y) e
    have eq := s.mark.thin yb.1 hz yz
    subst y
    have ba : b = a := Subtype.ext (yb.2.symm.trans za.2)
    have ji : j = i := s.unique (show x ∈ s.C j from ey ▸ visit yb hj)
      (show x ∈ s.C i from u ▸ visit za hi)
    exact Prod.ext ba ji
  · intro x y
    constructor
    · intro r
      obtain ⟨z,hz,e⟩ := s.mark.hit x
      let a : A := ⟨key z,mem_image_of_mem key hz⟩
      have za : z ∈ B a := ⟨hz,rfl⟩
      obtain ⟨i,hi,u⟩ := reach a z za x (t.equiv.symm e)
      obtain ⟨j,hj,v⟩ := reach a z za y (t.equiv.trans (t.equiv.symm e) r)
      exact ⟨a,z,za,i,hi,j,hj,u,v⟩
    · rintro ⟨a,z,_,i,_,j,_,rfl,rfl⟩
      exact t.equiv.trans (t.equiv.symm (mv i z)) (mv j z)

end AF

variable [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X]

theorem AFTower.levels (t : AFTower R) : Nonempty (AF.Levels R) := by
  obtain ⟨s⟩ := AF.sheets t
  exact s.levels t

theorem IsAF.levels (h : IsAF R) :
    ∃ E : ℕ → X → X → Prop, (∀ n, Nonempty (AF.Levels (E n))) ∧
      (∀ n x y, E n x y → E (n+1) x y) ∧ ∀ x y, R x y ↔ ∃ n, E n x y := by
  obtain ⟨E,t,i,u⟩ := h
  exact ⟨E,fun n => (t n).levels,i,u⟩

end Paper9
