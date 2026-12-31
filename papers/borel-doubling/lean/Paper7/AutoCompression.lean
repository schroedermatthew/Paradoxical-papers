import Paper7.AutoOmissions
import Paper7.AutoCertificates
import Paper7.Compression

/-!
# Paper 7, §§10.1–10.2. Uniform bounds and finite Borel pieces

These four predicates retain the order of the quantifiers in §10. The
finite list of allowed words is a consequence of the uniform step bound.
-/

noncomputable section
open Classical Function Set

namespace Paper7.Auto
open Paper7.Ordering

variable {G I X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

/-- §10(1). Uniformly bounded injection missing at least one point in
every orbit. Increase a zero bound to one if necessary. -/
def Omissions (s : I → G) (X : Type) [MulAction G X] [MeasurableSpace X] : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ ∃ f : X → X, Measurable f ∧ Injective f ∧
    (∀ x, Steps (Generator s) r x (f x)) ∧ ∀ x, ∃ g : G, g • x ∉ range f

/-- §10(2). One common bound for the ray steps. -/
def RayPartition (s : I → G) (X : Type) [MulAction G X] [MeasurableSpace X] : Prop :=
  ∃ r : ℕ, Nonempty (Lists.Rays (Steps (Generator s (X := X)) r))

/-- §10(3). A Borel transversal of the automorphism's own orbits. -/
def TransverseOrbits (s : I → G) (X : Type) [MulAction G X] [MeasurableSpace X] : Prop :=
  ∃ r : ℕ, ∃ (F : X ≃ᵐ X) (D : Set X), InfiniteOrbits F ∧ Transversal F D ∧
    ∀ x, Steps (Generator s) r x (F x)

/-- §10(4). The ordered list indexed by k has k+2 entries. -/
def ListLimit (s : I → G) (X : Type) [MulAction G X] [MeasurableSpace X] : Prop :=
  ∃ r : ℕ, ∃ b : ∀ k, Lists.Block (Steps (Generator s (X := X)) r) k,
    Lists.Stable b ∧ Lists.Bounded b

/-- The finite Borel compression in Theorem C. No measurable space on
the group is assumed. -/
def FiniteCompression (G X : Type) [Group G] [MulAction G X] [MeasurableSpace X] : Prop :=
  ∃ w : X → G, (range w).Finite ∧ (∀ g, MeasurableSet {x | w x = g}) ∧
    Injective (fun x => w x • x) ∧ ∀ x, ∃ g : G, g • x ∉ range (fun y => w y • y)

variable {s : I → G}

theorem RayPartition.transverse [StandardBorelSpace X] (h : RayPartition s X) :
    TransverseOrbits s X := by
  obtain ⟨r,⟨a⟩⟩ := h
  exact ⟨2*r,transversal_of_rays a⟩

theorem TransverseOrbits.omissions (h : TransverseOrbits s X) : Omissions s X := by
  obtain ⟨r,F,D,hi,hd,hb⟩ := h
  obtain ⟨f,hf,hinj,hs,ho⟩ := omissions_of_transversal F D hi hd hb
  exact ⟨r+1,by omega,f,hf,hinj,fun x => (hs x).weaken (by omega),ho⟩

theorem rays_iff_listLimit [StandardBorelSpace X] :
    RayPartition s X ↔ ListLimit s X :=
  exists_congr fun _ => Lists.rays_iff_lists

omit [MeasurableSpace X] in
theorem list_steps (s : I → G) (l : List I) (x : X) :
    Steps (Generator s) l.length x ((l.map s).prod • x) := by
  induction l with
  | nil => simp only [List.map_nil,List.prod_nil,one_smul]; exact .stay _
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,mul_smul]
    exact ih.join (.edge ⟨i,rfl⟩) (by simp)

/-- A finite list of group moves has a common word bound. -/
theorem FiniteCompression.omissions (h : FiniteCompression G X) (s : I → G)
    (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) : Omissions s X := by
  obtain ⟨w,hf,hm,hi,ho⟩ := h
  choose l hl using hgen
  obtain ⟨N,hN⟩ := (hf.image fun g => (l g).length).bddAbove
  refine ⟨N+1,by omega,fun x => w x • x,?_,hi,?_,ho⟩
  · let : Fintype (range w) := hf.fintype
    have hw : Pairing.BorelChoice (fun x => (⟨w x,mem_range_self _⟩ : range w)) := by
      intro t
      simpa only [Subtype.ext_iff] using hm t.val
    exact measurable_switch hw (fun t x => t.val • x) (fun t => hg t.val)
  · intro x
    have hstep := list_steps s (l (w x)) x
    rw [hl] at hstep
    exact hstep.weaken (Nat.le_succ_of_le (hN ⟨w x,mem_range_self _,rfl⟩))

/-- A Borel map of uniform displacement is a finite group-piece map. -/
theorem Omissions.compression [MeasurableEq X] [Fintype I]
    (h : Omissions s X) (hs : ∀ i, ∃ j, s j = (s i)⁻¹)
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) : FiniteCompression G X := by
  obtain ⟨r,_,f,hf,hi,hb,ho⟩ := h
  let val := fun w : BoundedWord I r => (w.letters.map s).prod
  let S := (Set.finite_range val).toFinset
  have hS : ∀ x, Lists.Allowed S x (f x) := by
    intro x
    obtain ⟨w,hw,he⟩ := steps_word s hs (hb x)
    have hmem : (w.map s).prod ∈ S :=
      (Set.finite_range val).mem_toFinset.mpr ⟨(⟨w,hw⟩ : BoundedWord I r),rfl⟩
    exact ⟨_,hmem,he⟩
  obtain ⟨w,hw,hm,_,he⟩ := Lists.first_move hg hf hS
  refine ⟨w,hw,hm,?_⟩
  rw [show (fun x => w x • x) = f from funext he]
  exact ⟨hi,ho⟩

theorem compression_iff_omissions [MeasurableEq X] [Fintype I] (s : I → G)
    (hs : ∀ i, ∃ j, s j = (s i)⁻¹) (hgen : ∀ u : G, ∃ l : List I, (l.map s).prod = u)
    (hg : ∀ u : G, Measurable (fun x : X => u • x)) :
    FiniteCompression G X ↔ Omissions s X :=
  ⟨fun h => h.omissions s hgen hg, fun h => h.compression hs hg⟩

end Paper7.Auto

