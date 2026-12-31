import LampQueries.Overlap
import LampQueries.Minimum
import LampQueries.Basis

/-! # §5. One finite rule and its deterministic overlap test -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampQueries.Box

variable {N : ℕ}

def inputs (N d : ℕ) :=
  (window N 1 ×ˢ range d).image fun z => address N z.1 z.2

theorem input_count (N d : ℕ) : (inputs N d).card ≤ N^(N+1)*d :=
  card_image_le.trans_eq (by rw [card_product,card,card_range])

theorem input_radius {d : ℕ} {v : W} (h : v ∈ inputs N d) :
    wordLength v ≤ 3*N*N+N+2*J N+d := by
  obtain ⟨⟨g,k⟩,hk,rfl⟩ := mem_image.mp h
  have e := mem_product.mp hk
  exact (address_cost e.1 k).trans (Nat.add_le_add_left (mem_range.mp e.2) _)

def priority (N d : ℕ) (x : X) (g : W) :=
  Fair.value fun k : Fin d => x (address N g k.val)

/-- Consecutive blocks for consecutive keys. Inside a block use a
fixed enumeration of the window, independent of the input. -/
def orderKey (f : ↥(window N 1) → ℕ) (z : ↥(window N 1)) :=
  f z * Fintype.card ↥(window N 1) + (Fintype.equivFin _ z).val

theorem strict {f : ↥(window N 1) → ℕ} {z y : ↥(window N 1)} (h : f z < f y) :
    orderKey f z < orderKey f y := by
  have e := Nat.mul_le_mul_right (Fintype.card ↥(window N 1)) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at e
  have b := (Fintype.equivFin _ z).isLt
  unfold orderKey
  omega

def pick (pos : 0 < N) (f : ↥(window N 1) → ℕ) :=
  (univ.exists_min_image (orderKey f)
    (show (univ : Finset ↥(window N 1)).Nonempty from by
      obtain ⟨i,hi⟩ := nonempty pos 1
      exact ⟨⟨i,hi⟩,mem_univ _⟩)).choose

def selected (pos : 0 < N) (d : ℕ) (x : X) : W :=
  (pick pos (fun g => priority N d x g.val)).val

def rule (pos : 0 < N) (d : ℕ) (x : X) := (selected pos d x).height

theorem reads (pos : 0 < N) (d : ℕ) : Reads (inputs N d) (rule pos d) := by
  intro x y h
  have e : (fun g : ↥(window N 1) => priority N d x g.val) =
      (fun g : ↥(window N 1) => priority N d y g.val) := by
    funext g
    unfold priority
    congr 1
    funext k
    exact h _ (mem_image.mpr ⟨(g.val,k.val),mem_product.mpr
      ⟨g.property,mem_range.mpr k.isLt⟩,rfl⟩)
  rw [rule,rule,selected,selected,e]

theorem selects (pos : 0 < N) (d : ℕ) (x : X) {g : W} (m : g ∈ window N 1)
    (best : ∀ h ∈ window N 1, g ≠ h → priority N d x g < priority N d x h) :
    selected pos d x = g := by
  by_contra e
  let f := fun z : ↥(window N 1) => priority N d x z.val
  have b := best _ (pick pos f).property (Ne.symm e)
  have h : (univ : Finset ↥(window N 1)).Nonempty := ⟨⟨g,m⟩,mem_univ _⟩
  exact (strict (f := f) (z := ⟨g,m⟩) (y := pick pos f) b).not_ge ((univ.exists_min_image (orderKey f) h).choose_spec.2 ⟨g,m⟩ (mem_univ _))

abbrev Pool (N : ℕ) (s : W) := ↥(window N 1 ∪ window N s)

def alloc (N d : ℕ) (s : W) (z : Pool N s × Fin d) := address N z.1.val z.2.val

theorem transported (N d : ℕ) (s : W) (x : X) (g : W) :
    priority N d (act s x) g = priority N d x (s⁻¹*g) := by
  simp [priority,act,address,mul_assoc]

theorem agree (pos : 0 < N) {d : ℕ} {s : W} {x : X} {g : Pool N s}
    (win : x ∈ Fair.wins (alloc N d s) g)
    (good : g.val ∉ edge (window N 1) (window N s)) :
    rule pos d (act s x) = rule pos d x + s.height := by
  have l : g.val ∈ window N 1 := by
    by_contra h
    exact good (mem_union_right _ (mem_sdiff.mpr
      ⟨(mem_union.mp g.property).resolve_left h,h⟩))
  have r : g.val ∈ window N s := by
    by_contra h
    exact good (mem_union_left _ (mem_sdiff.mpr ⟨l,h⟩))
  have left : selected pos d x = g.val := by
    refine selects pos d x l fun h m ne => ?_
    exact win ⟨h,mem_union_left _ m⟩ (fun e => ne (congrArg Subtype.val e))
  have right : selected pos d (act s x) = s*g.val := by
    refine selects pos d _ ((moved s).mp r) fun h m ne => ?_
    have h' : s⁻¹*h ∈ window N s := (moved s).mpr (by simpa)
    rw [transported,transported,inv_mul_cancel_left]
    exact win ⟨s⁻¹*h,mem_union_right _ h'⟩ (fun e => ne
      (by rw [show g.val = s⁻¹*h from congrArg Subtype.val e,mul_inv_cancel_left]))
  rw [rule,rule,right,left,mul_height,add_comm]

end LampQueries.Box
