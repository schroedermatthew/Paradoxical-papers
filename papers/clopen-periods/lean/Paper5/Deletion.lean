import Paper5.ReductionBoundary

/-! # Finite deletions and one end (§14.1)

Deleted vertices are left isolated. This does not change any infinite
component. Removed edges can be listed in either orientation.
-/

namespace Paper5.Reduction.Deletion
open Classical Finset Relation
open scoped Pointwise
variable {G : Type} [Group G] {S D : Finset G} {P : G → G → Prop}

def block (P : G → G → Prop) (x : G) := {y | EqvGen P x y}

def UniqueInfinite (P : G → G → Prop) : Prop :=
  ∃! B : Set G, B.Infinite ∧ ∃ x, B = block P x

def vertices (S D : Finset G) (x y : G) :=
  x ∉ D ∧ y ∉ D ∧ ∃ s ∈ S, x*s = y

def edges (S : Finset G) (E : Finset (G × G)) (x y : G) :=
  (x,y) ∉ E ∧ (y,x) ∉ E ∧ ∃ s ∈ S, x*s = y

variable (gen : Subgroup.closure (S : Set G) = ⊤)
  (sym : ∀ s ∈ S, s⁻¹ ∈ S)

include gen sym in
/-- A finite exceptional set of origins leaves only finitely many components.
Start at the identity or immediately after a missing step. -/
theorem cover (kept : ∀ x ∉ D, ∀ s ∈ S, P x (x*s)) :
    ∃ T : Finset G, ∀ y, ∃ x ∈ T, y ∈ block P x := by
  let T := insert (1 : G) (D * S)
  let B := fun y => ∃ x ∈ T, y ∈ block P x
  have step (s : G) (hs : s ∈ S) (y : G) (hy : B y) : B (y*s) := by
    by_cases h : y ∈ D
    · exact ⟨_,mem_insert_of_mem (mem_mul.mpr ⟨_,h,_,hs,rfl⟩),EqvGen.refl _⟩
    obtain ⟨x,hx,e⟩ := hy
    exact ⟨_,hx,EqvGen.trans _ _ _ e (.rel _ _ (kept _ h _ hs))⟩
  have all (s : G) : ∀ y, B (y*s) ↔ B y := by
    have mem : s ∈ Subgroup.closure (S : Set G) := by rw [gen]; trivial
    induction mem using Subgroup.closure_induction with
    | mem s hs =>
      exact fun y => ⟨fun h => by simpa using step _ (sym s hs) _ h,step _ hs _⟩
    | one => simp
    | mul s t _ _ a b => intro y; rw [← mul_assoc,b,a]
    | inv s _ a => intro y; simpa using (a (y*s⁻¹)).symm
  have root : B 1 := ⟨1,mem_insert_self _ _,EqvGen.refl _⟩
  exact ⟨T,fun y => by simpa using (all y 1).mpr root⟩

include gen sym in
theorem large_block (kept : ∀ x ∉ D, ∀ s ∈ S, P x (x*s))
    {A : Set G} (ha : A.Infinite) :
    ∃ x ∈ A, (block P x).Infinite := by
  obtain ⟨T,hT⟩ := cover gen sym kept
  by_contra! bad
  apply ha
  let L := {x ∈ (T : Set G) | (block P x).Finite}
  have fin : L.Finite := T.finite_toSet.subset fun _ h => h.1
  apply (fin.biUnion (fun x hx => (show (block P x).Finite from hx.2))).subset
  intro y hy
  obtain ⟨x,hx,hxy⟩ := hT y
  have sub : block P x ⊆ block P y :=
    fun _ he => EqvGen.trans _ _ _ (.symm _ _ hxy) he
  exact Set.mem_iUnion₂.mpr ⟨x,⟨hx,(bad y hy).subset sub⟩,hxy⟩

include gen sym in
theorem unique [Infinite G] (o : OneEnd G) (kept : ∀ x ∉ D, ∀ s ∈ S, P x (x*s)) :
    UniqueInfinite P := by
  obtain ⟨x,_,hx⟩ := large_block gen sym kept (Set.infinite_univ (α := G))
  have cut : Cut (block P x) := by
    apply cut_of_steps gen sym D D.finite_toSet
    intro y hy s hs h
    exact by_contra fun hn => h (.trans _ _ _ hy (.rel _ _ (kept _ hn _ hs)))
  have fin := o _ cut hx
  refine ⟨block P x,⟨hx,x,rfl⟩,?_⟩
  rintro _ ⟨hy,y,rfl⟩
  have hxy : EqvGen P x y := by
    by_contra hn
    apply hy
    exact fin.subset fun z hz he => hn (.trans _ _ _ he (.symm _ _ hz))
  ext z
  exact ⟨fun e => EqvGen.trans _ _ _ hxy e,
    fun e => EqvGen.trans _ _ _ (.symm _ _ hxy) e⟩

include gen sym in
/-- A retained relation that respects a cut cannot have one infinite
component when both sides of the cut are infinite. -/
theorem respect (kept : ∀ x ∉ D, ∀ s ∈ S, P x (x*s)) (u : UniqueInfinite P)
    {A : Set G} (inside : ∀ x y, P x y → (x ∈ A ↔ y ∈ A)) (h : A.Infinite) :
    Aᶜ.Finite := by
  by_contra hn
  obtain ⟨x,hx,a⟩ := large_block gen sym kept h
  obtain ⟨y,hy,b⟩ := large_block gen sym kept (show Aᶜ.Infinite from hn)
  have same : block P x = block P y := u.unique ⟨a,x,rfl⟩ ⟨b,y,rfl⟩
  have e : EqvGen P x y := show y ∈ block P x by rw [same]; exact EqvGen.refl _
  have iff : ∀ v w, EqvGen P v w → (v ∈ A ↔ w ∈ A) := by
    intro v w hvw
    induction hvw with
    | rel _ _ t => exact inside _ _ t
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  exact hy ((iff x y e).mp hx)

include sym in
theorem keep_vertices (D : Finset G) :
    ∀ x ∉ D ∪ D*S, ∀ s ∈ S, vertices S D x (x*s) := by
  intro x hx s hs
  obtain ⟨h1,h2⟩ := not_or.mp (mt mem_union.mpr hx)
  exact ⟨h1,fun bad => h2 (mem_mul.mpr ⟨_,bad,_,sym s hs,mul_inv_cancel_right x s⟩),
    s,hs,rfl⟩

theorem keep_edges (S : Finset G) (E : Finset (G × G)) :
    ∀ x ∉ E.image Prod.fst ∪ E.image Prod.snd, ∀ s ∈ S, edges S E x (x*s) := by
  intro x hx s hs
  obtain ⟨h1,h2⟩ := not_or.mp (mt mem_union.mpr hx)
  exact ⟨fun t => h1 (mem_image.mpr ⟨_,t,rfl⟩),
    fun t => h2 (mem_image.mpr ⟨_,t,rfl⟩),s,hs,rfl⟩

include gen sym in
theorem vertex_iff [Infinite G] :
    OneEnd G ↔ ∀ D : Finset G, UniqueInfinite (vertices S D) := by
  refine ⟨fun o D => unique gen sym o (keep_vertices sym D),?_⟩
  intro u A a ha
  obtain ⟨D,hd⟩ := a S
  refine respect gen sym (keep_vertices sym D) (u D) ?_ ha
  rintro x _ ⟨hx,_,s,hs,rfl⟩
  exact (hd x hx s hs).symm

include gen sym in
theorem edge_iff [Infinite G] :
    OneEnd G ↔ ∀ E : Finset (G × G), UniqueInfinite (edges S E) := by
  refine ⟨fun o E => unique gen sym o (keep_edges S E),?_⟩
  intro u A a ha
  obtain ⟨D,hd⟩ := a S
  let E := (D ×ˢ S).image fun t => (t.1,t.1*t.2)
  refine respect gen sym (keep_edges S E) (u E) ?_ ha
  rintro x _ ⟨hx,_,s,hs,rfl⟩
  exact (hd x (fun t => hx (mem_image.mpr ⟨(x,s),mem_product.mpr ⟨t,hs⟩,rfl⟩)) s hs).symm

end Paper5.Reduction.Deletion
