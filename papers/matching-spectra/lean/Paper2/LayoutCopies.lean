import Paper2.LayoutLeaves
import Paper2.LayoutMass

/-! The charge-preserving coordinates of the copies in §7.1 and the
fixed forest of §7.2. Only the names outside the terminal family need
the successive matching construction. -/

noncomputable section
open Classical TopologicalSpace
namespace Paper2.Layout
open Filling CompletionColors Cells
variable {d t : ℕ} {g : Fin t → ℕ} {V : Type}

abbrev Terminal (d : ℕ) (g : Fin t → ℕ) := {a : Map d g // a.role = .terminal}

def copies (r : V → Site d g) : Set V :=
  {x | ∃ e, r x = .aux (.r₀ e) ∨ r x = .aux (.r₁ e)}

private theorem terminal_side (r : V → Site d g) (j : Terminal d g) :
    src r j.val ⊆ copies r ∨ dst r j.val ⊆ copies r := by
  obtain ⟨a,h⟩ := j
  cases a with
  | terminal₀ e => exact .inr fun _ hx => ⟨e,.inr hx⟩
  | terminal₁ e => exact .inl fun _ hx => ⟨e,.inl hx⟩
  | _ => cases h

private theorem terminal_unique (r : V → Site d g) (x : V) (j k : Terminal d g)
    (hj : x ∈ src r j.val ∪ dst r j.val) (hk : x ∈ src r k.val ∪ dst r k.val) :
    j = k := by
  obtain ⟨a,ha⟩ := j
  obtain ⟨b,hb⟩ := k
  apply Subtype.ext
  cases a <;> cases ha
  all_goals cases b <;> cases hb
  all_goals
    simp only [src, dst, Set.mem_union, Set.mem_ofPred_eq, Map.source, Map.target] at hj hk
    grind

private theorem terminal_zero (j : Terminal d g) (k : Index d g) :
    Map.weight k j.val = 0 := by
  obtain ⟨a,h⟩ := j
  cases a <;> first | rfl | cases h

variable [TopologicalSpace V] {G : Graph V (Color d)} {r : V → Site d g} {μ : Index d g → Set V → ℚ}
    [CompactSpace V] [MetrizableSpace V] [ZeroDimensionalSpace V]

/-- The charge on every clopen is transported under a copy identification. -/
def IsCopy (μ : Index d g → Set V → ℚ) (A B : Set V) : Prop :=
  ∃ f : A ≃ₜ B, ∀ U, IsClopen U → value (vector μ) A U = value (vector μ) B (f '' U)

/-- Identify both families of auxiliary cells before choosing any additional
matching. The terminal maps are oriented from side zero to side one. -/
theorem Seed.identifications (S : Seed G r μ) :
    (∀ j : Terminal d g, IsCopy μ (src r j.val) (dst r j.val)) ∧
    ∀ e, IsCopy μ (fiber r (.end₀ e)) (fiber r (.aux (.j₀ e))) ∧
      IsCopy μ (fiber r (.end₁ e)) (fiber r (.aux (.j₁ e))) := by
  let := metrizableSpaceMetric V
  have pair (s t : Site d g) (hs : s ≠ .old) (ht : t ≠ .old)
      (he : ∀ k : Index d g, Site.mass k s = Site.mass k t) :
      IsCopy μ (fiber r s) (fiber r t) := by
    apply homogeneous_filling (fun k => (S.inv k).1) S.fill _ _
      (S.lc.isClopen_fiber _) (S.lc.isClopen_fiber _) (S.hit s hs) (S.hit t ht)
    exact funext fun k => (S.mass k s hs).trans ((he k).trans (S.mass k t ht).symm)
  constructor
  · rintro ⟨a,h⟩
    cases a with
    | terminal₀ e => exact pair (.end₀ e) (.aux (.r₁ e)) (by simp) (by simp) fun _ => rfl
    | terminal₁ e => exact pair (.aux (.r₀ e)) (.end₁ e) (by simp) (by simp) fun _ => rfl
    | _ => cases h
  · exact fun e => ⟨pair (.end₀ e) (.aux (.j₀ e)) (by simp) (by simp) fun _ => rfl,
      pair (.end₁ e) (.aux (.j₁ e)) (by simp) (by simp) fun _ => rfl⟩

/-- The terminal identifications are prescribed. First attach the copies
as leaves to the old and central forest. Then apply Lemma 4 to just the
remaining maps, keeping the prescribed identifications. -/
theorem Seed.extend_copies (S : Seed G r μ) (D : Graph V (Fin (d+1) ⊕ Bool))
    (hg : D.graph.IsAcyclic) (hl : D.left = G.left)
    (hu : ∀ x ∈ copies r, ∀ i, x ∉ D.active i)
    (f : ∀ j : Terminal d g, src r j.val ≃ₜ dst r j.val)
    (hf : ∀ (j : Terminal d g) U, IsClopen U →
      Cells.value (vector μ) (src r j.val) U = Cells.value (vector μ) (dst r j.val) (f j '' U))
    (p : Map d g → V) (hp : ∀ a, p a ∈ src r a) :
    ∃ H : Graph V (Name d g),
      Graph.SignedExtension D H μ (src r) (dst r) p (fun a k => Map.weight k a) ∧
      ∀ j : Terminal d g, ∀ x : src r j.val, H.turn (.inr j.val) x.val = (f j x).val := by
  have cl (U : Set (Site d g)) : IsClopen (r ⁻¹' U) := ⟨isOpen_compl_iff.mp (S.lc Uᶜ), S.lc U⟩
  have ha (a : Map d g) : IsClopen (src r a) := cl {s | a.source s}
  have hb (a : Map d g) : IsClopen (dst r a) := cl {s | a.target s}
  have hμ := fun k => (S.inv k).1
  obtain ⟨F,hF,ht,_⟩ := Graph.attach_copies D hg (copies r) hu hμ
    (fun j : Terminal d g => src r j.val) (fun j => dst r j.val)
    (fun j => p j.val) (fun j k => Map.weight k j.val) terminal_zero
    (fun j => ha j.val) (fun j => hb j.val)
    (fun j => by rw [hl]; exact S.left j.val) (fun j => by rw [hl]; exact S.right j.val)
    (terminal_side r) (terminal_unique r) f hf
  obtain ⟨L,hL⟩ := Graph.adjoin_signed_family F hF.acyclic hμ S.fill
    (fun j : {a : Map d g // a.role ≠ .terminal} => src r j.val)
    (fun j => dst r j.val) (fun j => p j.val) (fun j k => Map.weight k j.val)
    (fun j => ha j.val) (fun j => hb j.val)
    (fun j => by rw [hF.left,hl]; exact S.left j.val)
    (fun j => by rw [hF.left,hl]; exact S.right j.val)
    (fun j => iff_of_true (S.endpoints j.val).1 (S.endpoints j.val).2)
    (fun j _ => hp j.val) (fun j => S.balance j.val)
  obtain ⟨H,hH,keep⟩ := Graph.SignedExtension.combine (fun a : Map d g => a.role = .terminal)
    μ (src r) (dst r) p (fun a k => Map.weight k a) hF hL
  exact ⟨H,hH,fun j x => by rw [keep j]; exact ht j x⟩

end Paper2.Layout
