import Paper7.GreedyAction

/-! # Paper 7, §4.3. Universal covers of loopless Borel multigraphs

The color involutions commute with re-rooting, including at absent
colors. To use the generic bipartite tree presentation we carry one
auxiliary parity bit through the walk and then forget it. -/

noncomputable section
open Set Function Classical Paper7.Threshold
open Paper7.TreeGame (Star Opp D turn forget generator as_word)
open Paper7.Arrays.Example (Γ)
open Paper2.Marks (walk walk_append)
namespace Paper7.Arrows.Painting

variable {n : ℕ} {Y : Type} [MeasurableSpace Y] {u : Rule Y n} (p : Painting u)
  (nl : ∀ a, a.1 ≠ (u a).1)

def ins (x : Y) := Finset.univ.image fun i => p.col (x,i)
def outs (x : Y) := Finset.univ.image fun j => p.col (u.symm (x,j))

theorem in_iff (x : Y) (c : Palette n) :
    c ∈ p.ins x ↔ ∃ a : E Y n, a.1 = x ∧ p.col a = c := by
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact ⟨(x,i),rfl,e⟩
  · rintro ⟨⟨_,i⟩,rfl,rfl⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem out_iff (x : Y) (c : Palette n) :
    c ∈ p.outs x ↔ ∃ a, (u a).1 = x ∧ p.col a = c := by
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact ⟨u.symm (x,i),by simp,e⟩
  · rintro ⟨a,rfl,rfl⟩
    exact Finset.mem_image.mpr ⟨(u a).2,Finset.mem_univ _,by simp⟩

include nl in
theorem disjoint (x : Y) : Disjoint (p.ins x) (p.outs x) := by
  apply Finset.disjoint_left.mpr
  intro c hi ho
  obtain ⟨a,rfl,rfl⟩ := (p.in_iff _ _).mp hi
  obtain ⟨b,hb,he⟩ := (p.out_iff _ _).mp ho
  have e := p.proper b a true false hb he
  exact nl a (by rw [e] at hb; exact hb.symm)

def starAt (nl : ∀ a, a.1 ≠ (u a).1) (x : Y) : Star n where
  inc := p.ins x
  out := p.outs x
  sizeIn := by
    rw [ins,Finset.card_image_of_injective,Finset.card_univ,Fintype.card_fin]
    exact fun i j h => congrArg Prod.snd (p.proper (x,i) (x,j) false false rfl h)
  sizeOut := by
    rw [outs,Finset.card_image_of_injective,Finset.card_univ,Fintype.card_fin]
    intro i j h
    have e := p.proper (u.symm (x,i)) (u.symm (x,j)) true true (by simp [site]) h
    exact congrArg Prod.snd (u.symm.injective e)
  sep := p.disjoint nl x

theorem edge (x : Y) (c : Palette n) (h : (p.starAt nl x).has c) :
    Opp (p.starAt nl x) c (p.starAt nl (p.flip c x)) := by
  rcases h with hi|ho
  · obtain ⟨a,rfl,rfl⟩ := (p.in_iff _ _).mp hi
    exact .inr ⟨hi,(p.out_iff _ _).mpr ⟨a,(p.swaps a false).symm,rfl⟩⟩
  · obtain ⟨a,rfl,rfl⟩ := (p.out_iff _ _).mp ho
    exact .inl ⟨ho,(p.in_iff _ _).mpr ⟨a,(p.swaps a true).symm,rfl⟩⟩

def parity (c : Palette n) (z : Y × Bool) : Y × Bool :=
  (p.flip c z.1,if p.flip c z.1 = z.1 then z.2 else !z.2)

theorem flip_off (c : Palette n) (x : Y) (h : ¬ (p.starAt nl x).has c) : p.flip c x = x := by
  rcases p.cases_flip c x with e|⟨a,b,rfl,rfl,_⟩
  · exact e
  apply False.elim
  apply h
  cases b
  · exact .inl ((p.in_iff _ _).mpr ⟨a,rfl,rfl⟩)
  · exact .inr ((p.out_iff _ _).mpr ⟨a,rfl,rfl⟩)

def tree (x : Y) : Paper7.TreeGame.X n :=
  forget ((D n).fromAction p.parity (fun z => (p.starAt nl z.1,z.2)) (fun _ => false)
    (by
      rintro i ⟨z,b⟩
      by_cases e : p.flip i z = z
      · simp [parity,e]
      · simp [parity,p.involution i z,e,Ne.symm e])
    (by
      rintro i ⟨z,b⟩ h
      simp [parity,p.flip_off nl i z h])
    (by
      rintro i ⟨z,b⟩ h
      have a := p.edge nl z i h
      have ne : p.flip i z ≠ z := by
        intro e
        rw [e] at a
        exact a.elim (fun k => (p.starAt nl z).unique k.2 k.1)
          (fun k => (p.starAt nl z).unique k.1 k.2)
      exact ⟨a.elim (fun k => .inl k.2) (fun k => .inr k.2),
        show (if p.flip i z = z then b else !b) ≠ b by simp [ne],a⟩)
    (x,false))

end Paper7.Arrows.Painting
