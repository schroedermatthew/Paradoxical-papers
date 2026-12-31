import Paper7.CayleyForest
import Paper7.ComeagerDoubling

/-! # Paper 7, §13.3. Degree and acyclicity on the rigid rooted part -/

noncomputable section
open Set Function Classical SimpleGraph Paper2.Rooted Paper2.Marks
open Paper7.Arrays.Example (Γ)
open Paper7.Threshold Paper7.TreeGame
namespace Paper7.Comeager
variable {n : ℕ}

/-- No two physical vertices give one rooted type, at any rerooting. -/
def rigidTrees (n : ℕ) := {x : X n | ∀ g : Γ n, ¬ Collision turn (g • x)}

theorem rigidTrees_inv (g : Γ n) (x : X n) (hx : x ∈ rigidTrees n) :
    g • x ∈ rigidTrees n := by
  intro k
  rw [← mul_smul]
  exact hx _

theorem unique_paths (x : rigidTrees n) : ¬ Collision turn x.val := by
  simpa only [one_smul] using x.property 1

local instance rigidAction (n : ℕ) : MulAction (Γ n) (rigidTrees n) :=
  action (rigidTrees n) rigidTrees_inv

abbrev liveColors (x : X n) := (star x).inc ∪ (star x).out

theorem present (x : X n) (i : Palette n) :
    i ∈ liveColors x ↔ turn i x ≠ x := Finset.mem_union.trans active.symm

theorem reroot (i : Palette n) (x : rigidTrees n) :
    (advance i x).val = turn i x.val := generator_turn _ _

def treeNeighbors (x : rigidTrees n) :
    ↥(liveColors x.val) ≃ (graph n (rigidTrees n)).neighborSet x := by
  have ne (i : liveColors x.val) : x ≠ generator i.val • x := by
    intro e
    exact (present _ _).mp i.property ((reroot i.val x).symm.trans (congrArg Subtype.val e.symm))
  let f := fun i : liveColors x.val =>
      (⟨generator i.val • x,ne i,i.val,Or.inl rfl⟩ : (graph n (rigidTrees n)).neighborSet x)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j eq
    have a : advance i.val x = advance j.val x := congrArg Subtype.val eq
    have b : turn i.val x.val = turn j.val x.val := by rw [← reroot,← reroot,a]
    by_contra no
    exact unique_paths x ⟨[i.val],[j.val],
      ⟨⟨trivial,(present _ _).mp i.property⟩,by simp⟩,
      ⟨⟨trivial,(present _ _).mp j.property⟩,by simp⟩,
      fun h => no (Subtype.ext (List.cons.inj h).1),b⟩
  · rintro ⟨y,hy⟩
    have h : (graph n (rigidTrees n)).Adj x y := hy
    obtain ⟨i,hi⟩ := read_edge h.symm
    have a : turn i x.val = y.val := (reroot i x).symm.trans (congrArg Subtype.val hi)
    exact ⟨⟨i,(present _ _).mpr (by rw [a]; exact fun e => h.1 (Subtype.ext e.symm))⟩,
      Subtype.ext hi⟩

theorem tree_forest (n : ℕ) : (graph n (rigidTrees n)).IsAcyclic := by
  intro x p cycle
  obtain ⟨w,_,live,eq,nil,_⟩ := read_trail p cycle.isCircuit.isTrail
  let v := w.toList.map Sigma.fst
  have real : Live turn x.val v := (map_live Subtype.val_injective reroot v x).mp live
  have chain : v.IsChain (· ≠ ·) := (List.isChain_map Sigma.fst).mpr w.chain_ne
  have stop : walk turn v x.val = x.val := (map_walk reroot v x).symm.trans
    (congrArg Subtype.val eq)
  have nonempty : v ≠ [] := by
    intro e
    apply cycle.not_nil
    apply nil
    change w.toList.map Sigma.fst = [] at e
    rw [Monoid.CoprodI.Word.fstIdx, List.map_eq_nil_iff.mp e]
    rfl
  exact unique_paths x ⟨v,[],⟨real,chain⟩,⟨trivial,by simp⟩,nonempty,stop⟩

theorem tree_regular (n : ℕ) :
    ∃ _ : (graph n (rigidTrees n)).LocallyFinite,
      (graph n (rigidTrees n)).IsRegularOfDegree (2*n+1) := by
  let : (graph n (rigidTrees n)).LocallyFinite := fun x => Fintype.ofEquiv _ (treeNeighbors x)
  refine ⟨inferInstance,fun x => ?_⟩
  rw [← card_neighborSet_eq_degree,← Fintype.card_congr (treeNeighbors x),
    Fintype.card_coe,liveColors,Finset.card_union_of_disjoint (star x.val).sep,
    (star x.val).sizeIn,(star x.val).sizeOut]
  omega

end Paper7.Comeager
