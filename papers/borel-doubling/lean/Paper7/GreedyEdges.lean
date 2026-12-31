import Paper7.GreedyColor
import Paper7.TreeSpace

/-! # Paper 7, §4.2. Coloring individual occurrences of a tagged bijection

Parallel occurrences can be given different colors. A loop has two
incidences but needs only one entry in the set of competitors.
-/

noncomputable section
open Set Function Classical Paper7.Threshold
namespace Paper7.Arrows

variable {n : ℕ} {X : Type} [MeasurableSpace X]

abbrev Slot (n : ℕ) := Fin n ⊕ Fin (n+1)
abbrev E (X : Type) (n : ℕ) := X × Fin n
abbrev Rule (X : Type) [MeasurableSpace X] (n : ℕ) := E X n ≃ᵐ E X (n+1)
variable (u : Rule X n)

def atSlot : Slot n → X → E X n
  | .inl i, x => (x,i)
  | .inr i, x => u.symm (x,i)

def site (b : Bool) (a : E X n) := if b then (u a).1 else a.1

theorem measurable_slot (i : Slot n) : Measurable (atSlot u i) := by
  cases i with
  | inl i => exact measurable_id.prodMk measurable_const
  | inr i => exact u.symm.measurable.comp (measurable_id.prodMk measurable_const)

theorem measurable_site (b : Bool) : Measurable (site u b) := by
  cases b
  · exact measurable_fst
  · exact u.measurable.fst

theorem at_site (a : E X n) (b : Bool) : ∃ i, atSlot u i (site u b a) = a := by
  cases b
  · exact ⟨.inl a.2,rfl⟩
  · exact ⟨.inr (u a).2,u.symm_apply_apply a⟩

theorem slot_site (x : X) (i : Slot n) : ∃ b, site u b (atSlot u i x) = x := by
  cases i with
  | inl i => exact ⟨false,rfl⟩
  | inr i => exact ⟨true,by simp [site,atSlot]⟩

def neighbor (p : Bool × Slot n) (a : E X n) := atSlot u p.2 (site u p.1 a)

theorem symmetric (a : E X n) (p : Bool × Slot n) :
    ∃ q, neighbor u q (neighbor u p a) = a := by
  obtain ⟨b,hb⟩ := slot_site u (site u p.1 a) p.2
  obtain ⟨i,hi⟩ := at_site u a p.1
  exact ⟨(b,i),by change atSlot u i (site u b (atSlot u p.2 (site u p.1 a))) = a; rw [hb,hi]⟩

theorem degree (a : E X n) : (Greedy.near (neighbor u) a).card ≤ 4*n := by
  let F (b) := Finset.univ.image fun i => atSlot u i (site u b a)
  have size (b) : ((F b).erase a).card ≤ 2*n := by
    obtain ⟨i,hi⟩ := at_site u a b
    have e : a ∈ F b := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    have h : (F b).card ≤ n+(n+1) :=
      Finset.card_image_le.trans (by simp [Slot])
    rw [Finset.card_erase_of_mem e]
    omega
  have sub : Greedy.near (neighbor u) a ⊆ (F false).erase a ∪ (F true).erase a := by
    intro z hz
    simp only [Greedy.near,Finset.mem_erase,Finset.mem_image] at hz
    obtain ⟨hn,⟨b,i⟩,_,rfl⟩ := hz
    apply Finset.mem_union.mpr
    cases b
    · exact .inl (Finset.mem_erase.mpr ⟨hn,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    · exact .inr (Finset.mem_erase.mpr ⟨hn,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (by
    have := size false; have := size true; omega))

def Proper (c : E X n → Palette n) : Prop :=
  ∀ a b i j, site u i a = site u j b → c a = c b → a = b

theorem coloring [StandardBorelSpace X] :
    ∃ c : E X n → Palette n, Measurable c ∧ Proper u c := by
  obtain ⟨c,hc,h⟩ := Greedy.color (neighbor u)
    (fun i => (measurable_slot u i.2).comp (measurable_site u i.1)) (symmetric u) (degree u)
  refine ⟨c,hc,fun a b i j he eq => ?_⟩
  obtain ⟨k,hk⟩ := at_site u b j
  have e : neighbor u (i,k) a = b := by
    change atSlot u k (site u i a) = b
    rw [he,hk]
  by_contra ne
  exact h a (i,k) (by rw [e]; exact Ne.symm ne) (by rw [e]; exact eq)

end Paper7.Arrows
