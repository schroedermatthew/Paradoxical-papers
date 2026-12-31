import Paper7.StonePack

/-! # Paper 7 §§2.1 and 2.3. The open piece of a relative rearrangement

Start with the points of the clopen domain missed by the return map.
Each round applies both embeddings. The union is open, and on the
remaining closed set the return map has a unique inverse.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Stone.Splice

variable {X Y : Type} {B D : Set X} {V : Set Y} {f : X → Y} {g : Y → X}

theorem open_piece [TopologicalSpace X] (hb : IsClopen B) (closed : IsClosed (g '' V))
    (hf : MapsTo f B V) (hg : MapsTo g V B) (hi : InjOn g V)
    (op : IsOpenMap (g ∘ f)) :
    ∃ D ⊆ B, IsOpen D ∧ B \ D ⊆ g '' V ∧ ∀ y ∈ V, (g y ∈ D ↔ y ∈ f '' D) := by
  let a := fun n : ℕ => (g ∘ f)^[n] '' (B \ g '' V)
  let D := ⋃ n, a n
  have first : a 0 = B \ g '' V := image_id _
  have step (n : ℕ) : a (n+1) = (g ∘ f) '' a n := by
    simp only [a,iterate_succ',image_comp]
  have stages (n) : a n ⊆ B ∧ IsOpen (a n) := by
    induction n with
    | zero =>
      rw [first]
      exact ⟨sdiff_subset,hb.isOpen.inter closed.isOpen_compl⟩
    | succ n ih =>
      rw [step]
      refine ⟨?_,op _ ih.2⟩
      rintro _ ⟨x,hx,rfl⟩
      exact hg (hf (ih.1 hx))
  have sub : D ⊆ B := iUnion_subset fun n => (stages n).1
  refine ⟨D,sub,isOpen_iUnion fun n => (stages n).2,?_,?_⟩
  · rintro x ⟨hx,hx'⟩
    by_contra h
    exact hx' (mem_iUnion.mpr ⟨0,by rw [first]; exact ⟨hx,h⟩⟩)
  · intro y hy
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      cases n with
      | zero =>
        rw [first] at hn
        exact (hn.2 (mem_image_of_mem _ hy)).elim
      | succ n =>
        rw [step] at hn
        obtain ⟨x,hx,e⟩ := hn
        exact ⟨x,mem_iUnion.mpr ⟨n,hx⟩,hi (hf ((stages n).1 hx)) hy e⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n+1,by rw [step]; exact ⟨x,hn,rfl⟩⟩

theorem bijection (hf : MapsTo f B V) (fi : InjOn f B)
    (hg : MapsTo g V B) (gi : InjOn g V)
    (sub : D ⊆ B) (link : ∀ y ∈ V, g y ∈ D ↔ y ∈ f '' D)
    (w : X → Y) (onD : ∀ x ∈ D, w x = f x)
    (offD : ∀ x ∈ B \ D, w x ∈ V ∧ g (w x) = x) :
    BijOn w B V := by
  have maps : MapsTo w B V := by
    intro x hx
    by_cases h : x ∈ D
    · rw [onD x h]
      exact hf hx
    · exact (offD x ⟨hx,h⟩).1
  have test (x) (hx : x ∈ B) : w x ∈ f '' D ↔ x ∈ D := by
    constructor
    · intro h
      by_contra hn
      exact hn ((offD x ⟨hx,hn⟩).2 ▸ (link (w x) (maps hx)).mpr h)
    · intro h
      exact ⟨x,h,(onD x h).symm⟩
  refine ⟨maps,?_,?_⟩
  · intro x hx y hy e
    have same : x ∈ D ↔ y ∈ D := by rw [← test x hx,e,test y hy]
    by_cases h : x ∈ D
    · rw [onD x h,onD y (same.mp h)] at e
      exact fi hx hy e
    · exact (offD x ⟨hx,h⟩).2.symm.trans
        ((congrArg g e).trans (offD y ⟨hy,mt same.mpr h⟩).2)
  · intro y hy
    by_cases h : g y ∈ D
    · obtain ⟨x,hx,e⟩ := (link y hy).mp h
      exact ⟨x,sub hx,(onD x hx).trans e⟩
    · exact ⟨g y,hg hy,gi (maps (hg hy)) hy (offD _ ⟨hg hy,h⟩).2⟩

end Paper7.Stone.Splice
