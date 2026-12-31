import Paper7.RecurrentPrescribe

/-! # Paper 7 §§6.1 and 6.3. Local completions at the end of an edge

A tile is a legal finite interior with a bound on arrival levels.
At the fresh endpoint of an edge of level j, we may use a tile with
bound j and the required occupancy of the reverse slot. At positive
levels use the prescribed target even if the edge is blank or points
out of this tile. This uniform choice simplifies the bit control.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent

structure Tile (n : ℕ) where
  V : Finset Γ
  z : Raw
  legal : Interior n V z
  bound : ℕ
  capped : ∀ v ∈ V, ∀ j, (z (v,j)).inc.Nonempty → j ≤ bound

structure Place (n : ℕ) where
  tile : Tile n
  v : Γ
  mem : v ∈ tile.V

namespace Place
variable {n : ℕ}
def star (p : Place n) (i : ℕ) := p.tile.z (p.v,i)
def sends (p : Place n) (a : Slot) := a ∈ (p.star (level n a)).out
def gets (p : Place n) (a : Slot) := rev a ∈ (p.star (level n a)).inc
def inside (p : Place n) (a : Slot) := p.v * edge a ∈ p.tile.V

theorem no_both (p : Place n) (a : Slot) (ho : p.sends a) : ¬p.gets a :=
  p.tile.legal.sep _ p.mem _ _ ho

theorem any_slot (n j : ℕ) : ((plan n j).start,true) ∈ (plan n j).slots :=
  Rule.mem_slots.mpr ⟨le_rfl,stop_strict n j⟩

theorem choose_slot {j : ℕ} (a : Slot) (ha : a ∈ (plan n j).slots)
    (P : Prop) : ∃ f : ℕ → Slot, (∀ i, f i ∈ (plan n i).slots) ∧ (a = f j ↔ P) := by
  let f := fun i => if i = j then (if P then a else rev a) else ((plan n i).start,true)
  refine ⟨f,fun i => ?_,?_⟩
  · by_cases e : i = j
    · subst i
      rw [show f j = if P then a else rev a from ite_eq_left rfl]
      split
      · exact ha
      · exact rev_mem.mpr ha
    · simpa [f,e] using any_slot n i
  · by_cases h : P
    · simp [h,f]
    obtain ⟨i,_|_⟩ := a <;> simp [f,h,rev]

theorem fresh (hn : 2 ≤ n) (a : Slot) (P Q : Prop) (sep : P → ¬Q) :
    ∃ p : Place n, ¬p.inside a ∧ p.tile.bound = level n a ∧
      (p.sends a ↔ P) ∧ (p.gets a ↔ Q) := by
  obtain ⟨f,hf,eq⟩ := choose_slot a (slot_mem n a) P
  by_cases e : level n a = 0
  · obtain ⟨u,hu,ho,hi⟩ := Base.prescribe hn a (e ▸ slot_mem n a) P Q sep
    obtain ⟨z,hz,h0,hp⟩ := single u hu.1 hu.2.1 hu.2.2 f (fun i _ => hf i)
    have cap : ∀ v ∈ ({1} : Finset Γ), ∀ j, (z (v,j)).inc.Nonempty → j ≤ 0 := by
      intro v hv j inc
      obtain rfl := Finset.mem_singleton.mp hv
      by_contra! pos
      rw [(hp _ pos).2] at inc
      simp at inc
    let p : Place n := ⟨⟨{1},z,hz,0,cap⟩,1,Finset.mem_singleton_self _⟩
    refine ⟨p,?_,e.symm,?_,?_⟩
    · simpa [inside,p] using edge_ne_one a
    · simpa only [sends,p,star,e,h0] using ho
    · simpa only [gets,p,star,e,h0] using hi
  let j := level n a
  have pos : 0 < j := Nat.pos_of_ne_zero e
  let A := Base.optional Q (rev a)
  have sub : A ⊆ (plan n j).slots := by
    intro b hb
    obtain ⟨_,rfl⟩ := (Base.optional_mem Q (rev a) b).mp hb
    exact rev_mem.mpr (slot_mem _ _)
  have avoid : rev (f j) ∉ A := by
    intro h
    obtain ⟨q,hq⟩ := (Base.optional_mem _ _ _).mp h
    exact sep (eq.mp (rev_invol.injective hq).symm) q
  obtain ⟨z,hz,_,hp⟩ := many_arrivals hn pos (fun _ i => f i) (fun _ i => hf i) A sub avoid
  have cap : ∀ v ∈ vertices (plan n j).patch, ∀ i, (z (v,i)).inc.Nonempty → i ≤ j := by
    intro v _ i inc
    by_contra! lt
    rw [(hp _ _ lt.le).2] at inc
    simp [lt.ne'] at inc
  let p : Place n := ⟨⟨_,z,hz,j,cap⟩,1,target_root n pos⟩
  refine ⟨p,?_,rfl,?_,?_⟩
  · intro h
    have seen := (internal (complete n j) 1 a (target_root _ pos) h).1
    exact (Nat.lt_irrefl j) seen.earlier
  · change a ∈ (z (1,j)).out ↔ P
    rw [(hp _ _ le_rfl).1,Finset.mem_singleton]
    exact eq
  · change rev a ∈ (z (1,j)).inc ↔ Q
    rw [(hp _ _ le_rfl).2]
    simp [A,Base.optional_mem]

end Place
end Paper7.Recurrent