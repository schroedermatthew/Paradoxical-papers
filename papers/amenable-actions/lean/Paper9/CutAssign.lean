import Paper9.CutGreedy

/-! §2.2. Compactness turns the disjoint stars into a locally constant assignment for the whole target. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} [ContinuousConstSMul G X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]

variable (p : Packing G A B (Fin (n+1)) (Fin n))

variable {W : Set G} (bound : ∀ i x, Words W 1 (p.step i x).1)
include bound

lemma stars (ha : IsClopen A) (hb : IsClopen B) :
    ∃ f : X → Option G, Guarded p W f ∧ ∀ x ∈ B, Reaches W n f x := by
  let P (S : Set X) := ∀ f : X → Option G, Guarded p W f →
    ∃ h, Guarded p W h ∧ Ext f h ∧ ∀ x ∈ S, Reaches W n h x
  suffices h : P B by
    obtain ⟨f,hf,_,r⟩ := h (fun _ => none) ⟨⟨.const _,by simp⟩,by simp⟩
    exact ⟨f,hf,r⟩
  apply hb.1.isCompact.induction_on (p := P)
  · intro f hf
    exact ⟨f,hf,fun _ _ h => h,by simp⟩
  · intro S T sub h f hf
    obtain ⟨g,hg,e,r⟩ := h f hf
    exact ⟨g,hg,e,fun x hx => r x (sub hx)⟩
  · intro S T hs ht f hf
    obtain ⟨g,hg,e,r⟩ := hs f hf
    obtain ⟨k,hk,u,t⟩ := ht g hg
    refine ⟨k,hk,fun x a h => u x a (e x a h),?_⟩
    intro x hx
    rcases hx with h|h
    · obtain ⟨g,a,v,b⟩ := r x h
      exact ⟨g,a,v,u _ a b⟩
    exact t x h
  · intro x hx
    obtain ⟨N,hn,e,he,d⟩ := patch ha hb p bound x hx
    exact ⟨N,mem_nhdsWithin_of_mem_nhds hn,fun _ hf => patch_add p he d hf⟩

theorem assignment (ha : IsClopen A) (hb : IsClopen B) :
    ∃ r : X → G, IsLocallyConstant r ∧ (∀ y, Words W (4*n) (r y)) ∧ ∀ x ∈ B,
      Full p (fun y => some (r y)) (r x • x) := by
  obtain ⟨f,⟨hf,sg⟩,reach⟩ := stars p bound ha hb
  let J := {g : G | Words W (2*n) g}
  let O (g : J) := {x | f (g.val • x) ≠ none}
  have cl (g : J) : IsClopen (O g) :=
    ((hf.1.comp_continuous (continuous_const_smul g.val)).isClopen_fiber none).compl
  have all : B ⊆ ⋃ g, O g := by
    intro x hx
    obtain ⟨g,a,b,h⟩ := reach x hx
    exact mem_iUnion.mpr ⟨⟨g,b⟩,show f (g • x) ≠ none by rw [h]; simp⟩
  obtain ⟨T,ht⟩ := hb.1.isCompact.elim_finite_subcover O (fun g => (cl g).2) all
  let U := insert (⟨1,Words.one _⟩ : J) T
  let : Nonempty U := ⟨⟨⟨1,Words.one _⟩,Finset.mem_insert_self _ _⟩⟩
  let P (x : X) (g : U) := x ∈ O g.val
  obtain ⟨s,hs,sel⟩ := pick P (vector P fun g => test (cl g.val))
  let t (x : X) := if f x = none then (s x).val.val else 1
  have tl : IsLocallyConstant t := hf.1.comp₂ hs fun a g => if a = none then g.val.val else 1
  let r (x : X) := (f (t x • x)).getD 1 * t x
  have er : Ext f (fun y => some (r y)) := by
    intro y a e
    simp [r,t,e]
  refine ⟨r,(hf.1.comp_continuous (move tl)).comp₂ tl (fun a g => a.getD 1 * g),?_,?_⟩
  · intro y
    have a : Words W (2*n) (t y) := by
      unfold t
      split
      · exact (s y).val.property
      exact Words.one _
    have b : Words W (2*n) ((f (t y • y)).getD 1) := by
      cases e : f (t y • y) with
      | none => exact Words.one _
      | some g => exact sg _ _ e
    exact (b.mul a).mono (by omega)
  intro x hx
  have ne : f (t x • x) ≠ none := by
    by_cases he : f x = none
    · obtain ⟨g,hg,h⟩ := mem_iUnion₂.mp (ht hx)
      simp only [t,he,ite_true]
      exact sel x ⟨⟨g,Finset.mem_insert_of_mem hg⟩,h⟩
    simp [t,he]
  obtain ⟨a,h⟩ := Option.ne_none_iff_exists'.mp ne
  obtain ⟨d,hd⟩ := hf.2 _ _ h
  rw [show r x • x = a • t x • x by simp [r,h,mul_smul]]
  exact ⟨d,fun i => ⟨(hd i).1,er _ _ (hd i).2.1,(hd i).2.2⟩⟩

end Paper9.Cut
