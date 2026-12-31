import Paper9.CutShape

/-! §2.2. Reconstruct the original point from its assigned center and return motion. This works in the presence of stabilizers. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} 

variable {r : X → G} {T : Finset G} {I : Type}
def owner (r : X → G) (x : X) := r x • x
def send (r : X → G) (x : X) (a : G × I) := (a.1⁻¹ * r x,a.2)
def reserved (B : Set X) (r : X → G) (k : X → Plan G n) :=
  {x | x ∈ B ∧ r x ∈ (k (owner r x)).pool}

omit [TopologicalSpace X] in
lemma unpack {x : X} {a : G × I} (h : a.1 ∈ labels B T r (owner r x)) :
    let y := (send r x a).1 • x
    y ∈ B ∧ r y = a.1 ∧ owner r y = owner r x := by
  obtain ⟨_,hx,e⟩ := Finset.mem_filter.mp h
  change (a.1⁻¹ * r x) • x ∈ B ∧ _
  simp only [send,mul_smul]
  exact ⟨hx,e,by unfold owner at *; rw [e,smul_inv_smul]⟩

omit [TopologicalSpace X] in
lemma recover {x y : X} {a b : G × I}
    (ha : a.1 ∈ labels B T r (owner r x)) (hb : b.1 ∈ labels B T r (owner r y))
    (e : (send r x a).2 = (send r y b).2)
    (f : (send r x a).1 • x = (send r y b).1 • y) :
    owner r x = owner r y ∧ a = b := by
  have h := (unpack ha).2
  rw [f] at h
  have t := (unpack hb).2
  exact ⟨h.2.symm.trans t.2,Prod.ext (h.1.symm.trans t.1) e⟩

lemma choose_plans [ContinuousConstSMul G X] [CompactSpace X] (ha : IsClopen A) (hb : IsClopen B)
    (p : Packing G A B (Fin (n+1)) (Fin n)) (lc : IsLocallyConstant r)
    (hr : ∀ x, r x ∈ T) (h : ∀ x ∈ B, Full p (fun y => some (r y)) (owner r x)) :
    ∃ k : X → Plan G n, IsLocallyConstant k ∧ ∀ x ∈ B,
      Works (labels B T r (owner r x)) (slots p T r (owner r x)) (k (owner r x)) := by
  let : Nonempty (Fin (Width n)) := ⟨⟨0,by unfold Width; omega⟩⟩
  let : Nonempty (Plan G n) := ⟨⟨∅,id,fun g => (g,Classical.arbitrary _)⟩⟩
  have l := (labels_lc T r hb lc).comp₂ (slots_lc p T r ha hb lc) (fun D U => Works D U)
  obtain ⟨k,hk,w⟩ := pick _ l
  exact ⟨k,hk,fun x hx => w _ (enough p T r hr _ (h x hx))⟩

end Paper9.Cut
