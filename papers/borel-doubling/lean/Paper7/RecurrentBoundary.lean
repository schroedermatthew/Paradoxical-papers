import Paper7.RecurrentGuard

/-! # Paper 7 §6.1. The boundary of an interior in the free tree -/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent

/-- Induction over adjacent pairs inside the finite patch. -/
structure Connected (V : Finset Γ) : Prop where
  root : 1 ∈ V
  spread : ∀ P : Γ → Prop, P 1 → (∀ u ∈ V, ∀ a, u * edge a ∈ V → P u → P (u * edge a)) →
    ∀ v ∈ V, P v

theorem single_connected : Connected {1} := by
  exact ⟨Finset.mem_singleton_self _,fun _ h _ v hv => (Finset.mem_singleton.mp hv).symm ▸ h⟩

theorem patch_connected {n : ℕ} {F : Patch} (cl : Complete (plan n) F) (non : 1 ∈ vertices F) :
    Connected (vertices F) := by
  refine ⟨non,?_⟩
  intro P start step v hv
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
  have path := cl.path _ ht
  generalize t.1 = l at path ⊢
  induction path with
  | root => exact start
  | @step u a i _ _ src dst ih =>
    exact step _ (Site.vertex (i := i) ⟨u,src,rfl⟩) a
      (Site.vertex (i := i) ⟨u++[a],dst,rfl⟩) ih

theorem target_connected (n : ℕ) {j : ℕ} (pos : 0 < j) :
    Connected (vertices (plan n j).patch) :=
  patch_connected (complete n j) (target_root _ pos)

abbrev Boundary (V : Finset Γ) := {b : Γ × Slot // b.1 ∈ V ∧ b.1 * edge b.2 ∉ V}

namespace Boundary
variable {V : Finset Γ}

def base (b : Boundary V) := b.val.1
def slot (b : Boundary V) := b.val.2
def tip (b : Boundary V) := b.base * edge b.slot
def inner (b : Boundary V) (v : Γ) := Away b.slot (b.base⁻¹ * v)
def outer (b : Boundary V) (v : Γ) := Away (rev b.slot) (b.tip⁻¹ * v)
theorem base_mem (b : Boundary V) : b.base ∈ V := b.property.1
theorem tip_out (b : Boundary V) : b.tip ∉ V := b.property.2
@[simp] theorem inner_base (b : Boundary V) : b.inner b.base := by simp [inner]
@[simp] theorem outer_tip (b : Boundary V) : b.outer b.tip := by simp [outer]

theorem opposite (b : Boundary V) (v : Γ) : b.outer v ↔ ¬b.inner v := by
  rw [inner,outer,← away_opposite,tip,mul_inv_rev,mul_assoc,edge_rev]

theorem exit (b : Boundary V) {v : Γ} {a : Slot} (h : b.inner v)
    (e : b.outer (v * edge a)) : v = b.base ∧ a = b.slot := by
  rw [opposite,inner,← mul_assoc] at e
  obtain ⟨p,q⟩ := Away.exit h e
  exact ⟨inv_mul_eq_one.mp p |>.symm,q⟩

theorem covers (b : Boundary V) (h : Connected V) {v : Γ} (hv : v ∈ V) : b.inner v := by
  have dir (u : Γ) (a : Slot) (ha : u * edge a ∈ V) (hu : b.inner u) :
      b.inner (u * edge a) := by
    by_contra bad
    obtain ⟨rfl,rfl⟩ := b.exit hu ((b.opposite _).mpr bad)
    exact b.tip_out ha
  have all := h.spread (fun u => b.inner u ↔ b.inner 1) Iff.rfl
    (fun u hu a ha eq => by
      rw [← eq]
      refine ⟨fun x => ?_,dir _ _ ha⟩
      simpa [edge_rev] using dir (u*edge a) (rev a) (by simpa [edge_rev]) x)
  exact (all v hv).mpr ((all b.base b.base_mem).mp b.inner_base)

theorem exists_outer (h : Connected V) {v : Γ} (hv : v ∉ V) :
    ∃ b : Boundary V, b.outer v := by
  obtain ⟨u,hu,small⟩ := Finset.exists_min_image V
    (fun u => (u⁻¹ * v).toWord.length) ⟨1,h.root⟩
  have ne : u⁻¹ * v ≠ 1 := fun e => hv ((inv_mul_eq_one.mp e) ▸ hu)
  cases eq : (u⁻¹ * v).toWord with
  | nil => exact (ne (FreeGroup.toWord_eq_nil_iff.mp eq)).elim
  | cons a l =>
    have outside : u * edge a ∉ V := by
      intro ha
      have bound := small _ ha
      have e : ((u * edge a)⁻¹ * v).toWord = l := by
        rw [mul_inv_rev,mul_assoc,← edge_rev,head_step,rev_invol,eq]
        simp
      rw [eq,e] at bound
      simp at bound
    let b : Boundary V := ⟨(u,a),hu,outside⟩
    refine ⟨b,(b.opposite _).mpr ?_⟩
    change ¬Away a (u⁻¹ * v)
    simp [Away,eq]

end Boundary
end Paper7.Recurrent