import Paper8.GreedyStep

/-! §2. Induction over unprocessed source-move pairs. The next piece
goes into the target reserved for its label and all subsequent pieces
for that label avoid its closed image. -/

open Finset
open scoped Classical
noncomputable section
namespace Paper8.Greedy

variable {J G X L : Type} [Group G] [MulAction G X] [TopologicalSpace X]
    {l : J → G → L} {R P : J → Set X} {O : L → Set X} {T : Finset (J × G)}

def Plays (l : J → G → L) (T : Finset (J × G))
    (R P : J → Set X) (O : L → Set X) : Prop :=
  ∃ W : J × G → Set X,
    (∀ a ∈ T, IsOpen (W a) ∧ W a ⊆ P a.1 ∧ ∀ x ∈ W a, a.2 • x ∈ O (l a.1 a.2)) ∧
    (∀ j, ∀ x ∈ R j, ∃ b, (j,b) ∈ T ∧ x ∈ W (j,b)) ∧
    ∀ a ∈ T, ∀ b ∈ T, l a.1 a.2 = l b.1 b.2 →
      ∀ x ∈ W a, ∀ y ∈ W b, a.2 • x = b.2 • y → a = b

theorem insert_piece {i : J} {d : G} (hnew : (i,d) ∉ T) {V : Set X}
    (hv : IsOpen V) (hcl : closure V ⊆ P i ∩ ((fun x => d • x) ⁻¹' O (l i d)))
    {P' : J → Set X} (hp : ∀ j, P' j ⊆ P j)
    (tail : Plays l T (cut R i V) P'
      (cut O (l i d) ((fun x => d⁻¹ • x) ⁻¹' closure V))) :
    Plays l (insert (i,d) T) R P O := by
  obtain ⟨W,hw,cover,sep⟩ := tail
  let B (a : J × G) := if a = (i,d) then V else W a
  have old (a) (ha : a ∈ T) : B a = W a :=
    ite_eq_right (fun e : a = (i,d) => hnew (e ▸ ha))
  have fresh : B (i,d) = V := ite_eq_left rfl
  have apart {a : J × G} (ha : a ∈ T) (hl : l a.1 a.2 = l i d)
      {x y : X} (hx : x ∈ B a) (hy : y ∈ B (i,d)) (eq : a.2 • x = d • y) : False := by
    rw [old a ha] at hx
    rw [fresh] at hy
    apply ((hw a ha).2.2 x hx).2
    refine ⟨hl,?_⟩
    change d⁻¹ • (a.2 • x) ∈ closure V
    rw [eq,inv_smul_smul]
    exact subset_closure hy
  refine ⟨B,?_,?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|h
    · rw [fresh]
      exact ⟨hv,fun _ e => (hcl (subset_closure e)).1,fun _ e => (hcl (subset_closure e)).2⟩
    · rw [old _ h]
      exact ⟨(hw _ h).1, (hw _ h).2.1.trans (hp _),fun x hx => ((hw _ h).2.2 x hx).1⟩
  · intro j x hx
    by_cases h : j = i ∧ x ∈ V
    · obtain ⟨rfl,hx'⟩ := h
      exact ⟨d,mem_insert_self _ _,fresh.symm ▸ hx'⟩
    · obtain ⟨b,hb,hx'⟩ := cover j x ⟨hx,h⟩
      exact ⟨b,mem_insert_of_mem hb,(old _ hb).symm ▸ hx'⟩
  · intro a ha b hb hl x hx y hy he
    rcases mem_insert.mp ha with rfl|h₁ <;> rcases mem_insert.mp hb with rfl|h₂
    · rfl
    · exact (apart h₂ hl.symm hy hx he.symm).elim
    · exact (apart h₁ hl hx hy he).elim
    · rw [old _ h₁] at hx
      rw [old _ h₂] at hy
      exact sep _ h₁ _ h₂ hl x hx y hy he

variable [Fintype J] [ContinuousConstSMul G X] [NormalSpace X]
    {D : J → Finset G} {C : L → Set X}

theorem play (h : Ready D l T R P C O) : Plays l T R P O := by
  induction T using Finset.induction_on generalizing R P C O with
  | empty =>
    refine ⟨fun _ => ∅,by simp,?_,by simp⟩
    intro j x hx
    obtain ⟨b,hb,he⟩ := available D l (h.count j x hx)
    exact (notMem_empty _ (h.active j x hx b hb he)).elim
  | @insert a T ha ih =>
    obtain ⟨i,d⟩ := a
    obtain ⟨W,hw,hs,h'⟩ := step h
    exact insert_piece ha hw hs (cut_le _ _ _) (ih h')

end Paper8.Greedy
