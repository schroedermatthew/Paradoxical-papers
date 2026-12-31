import Paper2.RootedRows
import Paper2.Arrows

/-! §6.1. The level structure of the two old forests. A terminal has one
missing position, whose reserved vector is exactly the deficit. Every
component reaches a terminal by following increasing levels. -/

noncomputable section
open Classical
namespace Paper2.Rooted
open EdgeGame

variable {d m : ℕ} {β : Type} {w : β → ℕ}

namespace Menu
variable {K I S : Type} (M : Menu S K I d) [TopologicalSpace S] [DiscreteTopology S]

theorem active_show (x : M.rules.Full) (i : Fin d) :
    x ∈ M.graph.active (M.showColor (M.state x) i) ↔ M.live (M.entry (M.state x) i) := by
  constructor
  · rintro ⟨k,⟨j,hj⟩,hk⟩
    have hl : M.live (M.entry (M.state x) j) := hj.symm ▸ k.property.1
    have he := M.agrees _ j hl
    rw [hj,hk] at he
    exact M.distinct _ he ▸ hl
  · intro hi
    exact ⟨M.tag _ i hi,⟨i,rfl⟩,M.agrees _ _ hi⟩

theorem load_show {α : Type} [Zero α] (f : K → α) (x : M.rules.Full) (i : Fin d) :
    M.load f x (M.showColor (M.state x) i) =
      if M.live (M.entry (M.state x) i) then f (M.entry (M.state x) i) else 0 := by
  by_cases h : M.live (M.entry (M.state x) i)
  · rw [ite_eq_left h,← M.agrees _ _ h]
    exact M.value_eq f (M.tag _ i h) ⟨i,rfl⟩
  · rw [ite_eq_right h]
    exact (M.valid f).off _ _ (mt (M.active_show _ _).mp h)

end Menu

namespace Rows

namespace Stage
def level (s : Stage d m) : ℕ :=
  match s.index with
  | none => 0
  | some (false,j,_) => 2 * j.val + 1
  | some (true,j,_) => 2 * (j.val + 1)

def pivot (hd : 2 ≤ d) (s : Stage d m) : Fin d :=
  match s.index with
  | none => ⟨0,by omega⟩
  | some (_,_,i) => i

def endLevel (r : Bool) (k : Kind d β) : ℕ :=
  match k with
  | none => 0
  | some (b,j,_,_) => if r then (if b then 2 * (j+1) else 2*j) else 2*j+1

def vector (k : Kind d β) : β → ℕ :=
  match k with
  | none => 0
  | some (_,_,_,v) => v

theorem bound (s : Stage d m) : s.level ≤ 2*m := by
  rcases s with ⟨_|⟨_|_,j,l⟩⟩ <;> simp only [level] <;> omega

theorem endpoint (s : Stage d m) (R : Row d w) (i : Fin d) :
    s.entry R i ≠ none → endLevel s.side (s.entry R i) = s.level := by
  rcases s with ⟨_|⟨_|_,j,l⟩⟩ <;>
    simp only [entry,replace,X,Y] <;> split_ifs <;> simp [level,side,endLevel]

theorem forward (hd : 2 ≤ d) (s : Stage d m) (R : Row d w)
    (h : s.level ≠ 2*m) :
    endLevel (!s.side) (s.entry R (s.pivot hd)) = s.level + 1 := by
  rcases s with ⟨_|⟨_|_,j,l⟩⟩ <;>
    simp [level,pivot,entry,replace,X,Y,side] at h ⊢
  all_goals (try split_ifs) <;> simp [endLevel]
  all_goals omega

theorem missing (hd : 2 ≤ d) (hm : 0 < m) (s : Stage d m) (R : Row d w) (i : Fin d) :
    s.entry R i = none ↔ s.level = 2*m ∧ i = s.pivot hd := by
  rcases s with ⟨_|⟨_|_,j,l⟩⟩
  · simp [level,pivot,entry,X,hm.ne,hm.ne']
  · simp [level,pivot,entry,replace,X,Y,j.isLt.ne]
    split <;> simp <;> omega
  · by_cases a : i = l <;> simp [level,pivot,entry,replace,X,Y,a]

theorem vector_entry (s : Stage d m) (R : Row d w) (i : Fin d) :
    s.entry R i ≠ none → vector (s.entry R i) = R.vector i := by
  rcases s with ⟨_|⟨_|_,j,l⟩⟩ <;>
    simp only [entry,replace,X,Y] <;> split_ifs <;> simp [vector]

theorem left (s : Stage d m) (h : s.side = false) : s.level ≠ 2*m := by
  rcases s with ⟨_|⟨_|_,j,l⟩⟩ <;> simp [side,level] at h ⊢
  omega

end Stage

variable (w : β → ℕ) (hd : 2 ≤ d) (hm : 0 < m)
local notation "L" => layered w hd hm

def terminal : Set (L).rules.Full := {x | ((L).state x).1.level = 2*m}

theorem terminal_clopen : IsClopen (terminal w hd hm) :=
  (isClopen_discrete {s : Stage d m × Row d w | s.1.level = 2*m}).preimage
    (L).lc_state.continuous

theorem terminal_right : terminal w hd hm ⊆ (L).graph.leftᶜ :=
  fun x hx hl => ((L).state x).1.left hl hx

theorem advance (x : (L).rules.Full) (hx : x ∉ terminal w hd hm) :
    ∃ y, (L).graph.graph.Adj x y ∧ ((L).state y).1.level = ((L).state x).1.level + 1 := by
  let s := (L).state x
  let a := s.1.pivot hd
  have he : s.1.entry s.2 a ≠ none := fun h => hx ((s.1.missing hd hm s.2 a).mp h).1
  let k := (L).tag s a he
  have hk : (L).rules.has ((L).state x) k := ⟨a,rfl⟩
  let y := (L).rules.move k x
  refine ⟨y,⟨_,⟨k,hk,rfl⟩,(L).step_eq _ k hk rfl⟩,?_⟩
  obtain ⟨h,hs,_⟩ := (L).rules.neighbor k x.val.1 hk
  obtain ⟨j,hj⟩ := h
  let t := (L).state y
  change t.1.side ≠ s.1.side at hs
  change t.1.entry t.2 j = s.1.entry s.2 a at hj
  have he' : t.1.entry t.2 j ≠ none := hj.symm ▸ he
  have hb : t.1.side = !s.1.side := by
    cases u : t.1.side <;> cases v : s.1.side <;> simp_all
  have ht := t.1.endpoint t.2 j he'
  rw [hj,hb] at ht
  exact ht.symm.trans (s.1.forward hd s.2 hx)

theorem reach (x : (L).rules.Full) : ∃ y ∈ terminal w hd hm, (L).graph.graph.Reachable x y := by
  generalize e : 2*m - ((L).state x).1.level = n
  induction n generalizing x with
  | zero =>
    refine ⟨x,?_,.rfl⟩
    change ((L).state x).1.level = 2*m
    have := ((L).state x).1.bound
    omega
  | succ n ih =>
    have h : x ∉ terminal w hd hm := by
      change ((L).state x).1.level ≠ 2*m
      omega
    obtain ⟨y,hxy,hy⟩ := advance w hd hm x h
    obtain ⟨z,hz,hyz⟩ := ih y (by omega)
    exact ⟨z,hz,hxy.reachable.trans hyz⟩

def deficit (x : (L).rules.Full) : β → ℕ :=
  if x ∈ terminal w hd hm then ((L).state x).2.vector (((L).state x).1.pivot hd) else 0

theorem lc_deficit : IsLocallyConstant (deficit w hd hm) :=
  lc_if (terminal_clopen w hd hm)
    ((L).lc_state.comp fun s => s.2.vector (s.1.pivot hd)) (.const 0)

theorem slot_used (x : (L).rules.Full) (j : Fin d) :
    x ∈ (L).graph.active ((L).showColor ((L).state x) j) ↔
      ¬(x ∈ terminal w hd hm ∧ j = ((L).state x).1.pivot hd) :=
  ((L).active_show x j).trans (not_congr (((L).state x).1.missing hd hm _ _))

theorem degree (x : (L).rules.Full) :
    (∑ i, (L).graph.unitLoad x i) + (if x ∈ terminal w hd hm then 1 else 0) = d := by
  let a := ((L).state x).1.pivot hd
  let gap := if x ∈ terminal w hd hm then 1 else 0
  have h : gap = ∑ j : Fin d, if j = a then gap else 0 := by simp
  change (∑ i, (L).graph.unitLoad x i) + gap = d
  rw [(L).sum_entries x _ ((L).graph.valid_unit.off x),h,← Finset.sum_add_distrib]
  have e (i : Fin d) :
      (L).graph.unitLoad x ((L).showColor ((L).state x) i) + (if i = a then gap else 0) = 1 := by
    rw [Graph.unitLoad,slot_used]
    by_cases h : x ∈ terminal w hd hm <;> by_cases he : i = ((L).state x).1.pivot hd <;>
      simp [gap,h,a,he]
  simp [e]

theorem total (x : (L).rules.Full) :
    (∑ i, (L).load Stage.vector x i) + deficit w hd hm x = w := by
  let a := ((L).state x).1.pivot hd
  let g := deficit w hd hm x
  have h : g = ∑ j : Fin d, if j = a then g else 0 := by simp
  change (∑ i, (L).load Stage.vector x i) + g = w
  rw [(L).sum_entries x _ (((L).valid Stage.vector).off x),h,← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl ?_) ((L).state x).2.sum
  intro i _
  by_cases hx : x ∈ terminal w hd hm ∧ i = ((L).state x).1.pivot hd
  · rw [((L).valid Stage.vector).off _ _ (fun hf => (slot_used w hd hm x i).mp hf hx),
      ite_eq_left hx.2,zero_add]
    exact (ite_eq_left hx.1 : g = _).trans (congrArg ((L).state x).2.vector hx.2.symm)
  · have hl := ((L).active_show x i).mp ((slot_used w hd hm x i).mpr hx)
    have hv : Stage.vector ((L).entry ((L).state x) i) = ((L).state x).2.vector i :=
      ((L).state x).1.vector_entry _ _ hl
    rw [(L).load_show,ite_eq_left hl,hv]
    by_cases he : i = a
    · have hnt : x ∉ terminal w hd hm := fun hm' => hx ⟨hm',he⟩
      simp [g,deficit,hnt]
    · simp [he]

def arrows (b : β) : (L).graph.ArrowData (L).graph.left (w b) where
  interior := (L).graph.left
  inside := Set.Subset.rfl
  clopen := (L).graph.left_clopen
  old x i := (L).load Stage.vector x i b
  valid := ⟨fun x i hi => congrFun (((L).valid Stage.vector).off x i hi) b,
    fun x i hi => congrFun (((L).valid Stage.vector).symm x i hi) b⟩
  locally := ((L).lc_load Stage.vector).comp fun v i => v i b
  full x hx := by
    have hn : x ∉ terminal w hd hm := fun h => terminal_right w hd hm h hx
    simpa only [Pi.add_apply,Finset.sum_apply,deficit,ite_eq_right hn,Pi.zero_apply,add_zero]
      using congrFun (total w hd hm x) b
  bound x := by
    have he := congrFun (total w hd hm x) b
    rw [Pi.add_apply,Finset.sum_apply] at he
    exact Nat.le.intro he
  arrow _ _ := 0
  edges := ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  localArrow := .const _
  outgoing _ hx hn := (hn hx).elim
  incoming _ _ := Or.inl (by simp)

/-- Every coordinatewise allowable deficit occurs, with the displayed
slot left free for a choice of completion color. -/
theorem realize_deficit [Finite β] (z : β → ℕ) (hz : z ≤ w)
    (C : Fin d → Fin (d+1)) (hc : Function.Injective C) (a : Fin d) :
    ∃ x ∈ terminal w hd hm, deficit w hd hm x = z ∧ x ∉ (L).graph.active (C a) := by
  obtain ⟨f,ha,hf⟩ := exists_full_row hd a hz
  let R : Row d w := ⟨C,f,hc,hf⟩
  let s : Stage d m := ⟨some (true,⟨m-1,by omega⟩,a)⟩
  obtain ⟨x,hx,_⟩ := (L).rules.exists_full (L).extend (s,R) (fun _ => false)
  change (L).state x = (s,R) at hx
  have ht : x ∈ terminal w hd hm := by
    change ((L).state x).1.level = 2*m
    rw [hx]
    change 2 * (m-1+1) = _
    omega
  refine ⟨x,ht,?_,?_⟩
  · rw [deficit,ite_eq_left ht,hx]
    exact ha
  · intro h
    apply (slot_used w hd hm x a).mp _ ⟨ht,by rw [hx]; rfl⟩
    rw [hx]
    exact h

/-- §6.1. Lemma A.3 gives the simultaneous numerical table for
every Borel load covering the source side within the target capacity. -/
theorem obstruction [Finite β] {k : ℕ} {v : (L).rules.Full → Fin (d+1) → ℕ}
    (hv : (L).graph.Capacity (L).graph.left v k) (hb : Measurable v) :
    Nonempty (StarTable d m k w) := by
  have live : ∀ s, ∃ j, (layered w hd hm).live ((layered w hd hm).entry s j) := by
    rintro ⟨⟨_ | ⟨_ | _,j,u⟩⟩,R⟩
    · exact ⟨⟨0,by omega⟩,first_live w hd hm R _⟩
    · exact ⟨u,source_live w hd hm R j u u⟩
    · obtain ⟨l,hl⟩ := Stage.other hd u
      exact ⟨l,target_live w hd hm R j u l hl⟩
  obtain ⟨v,v₀,_,hs⟩ := (layered w hd hm).integer_values live hv hb
  refine ⟨⟨fun j c z => v (X m j c z),fun j c z => v (Y j c z),?_,?_,?_,?_⟩⟩
  · funext c z
    have e : (X m m c z : Kind d β) = none := by simp [X]
    change v (X m m c z) = 0
    rw [e]
    exact v₀ none (fun h => h.1 rfl)
  · exact fun C F hC hF => (hs (⟨none⟩,⟨C,F,hC,hF⟩)).2 rfl
  · intro C F hC hF j hj b
    rw [← sum_replace v b (fun i => X m j (C i) (F i)) (fun i => Y j (C i) (F i))]
    exact (hs (⟨some (false,⟨j,hj⟩,b)⟩,⟨C,F,hC,hF⟩)).1 rfl
  · intro C F hC hF j hj b
    rw [← sum_replace v b (fun i => Y j (C i) (F i)) (fun i => X m (j+1) (C i) (F i))]
    exact (hs (⟨some (true,⟨j,hj⟩,b)⟩,⟨C,F,hC,hF⟩)).2 rfl

private theorem full_borel {C S : Type} [Finite C] [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] (D : Rules C S d) :
    BorelSpace D.Full := inferInstance

/-- For the chosen depth, the old forest itself realizes the specified
list of source coverage counts in both regularity classes. -/
theorem coverage [Fintype β] (hd' : 3 ≤ d) {S : AddSubmonoid ℕ}
    (hs : AddSubmonoid.closure (insert d (Set.range w)) = S)
    (depth : ∀ k : ℕ, k ∉ S → k < (d-1)^(2*m)) :
    (L).graph.clopenCoverage (L).graph.left = S ∧
    (L).graph.borelCoverage (L).graph.left = (S : Set ℕ) := by
  have hlo : S ≤ (L).graph.clopenCoverage (L).graph.left := by
    rw [← hs,AddSubmonoid.closure_le]
    rintro k (he | ⟨b,he⟩) <;> subst k
    · refine ⟨(L).graph.unitLoad,(L).graph.valid_unit,(L).graph.lc_unit,fun x hx => ?_,fun x _ => ?_⟩
      · have h : x ∉ terminal w hd hm := fun h => terminal_right w hd hm h hx
        simpa [h] using (degree w hd hm x).ge
      · exact (Nat.le_add_right _ _).trans (degree w hd hm x).le
    · exact (arrows w hd hm b).offers
  have hi : (L).graph.borelCoverage (L).graph.left ⊆ (S : Set ℕ) := by
    rintro k ⟨v,hv,hb⟩
    have mem : insert d (Set.range w) ⊆ (S : Set ℕ) := hs ▸ AddSubmonoid.subset_closure
    exact table_obstruction hd' (mem (Set.mem_insert _ _))
      (fun b => mem (Or.inr ⟨b,rfl⟩)) depth (obstruction w hd hm hv hb).some
  have : BorelSpace (L).rules.Full := full_borel _
  have hle := (L).graph.coverage_mono (L).graph.left
  exact ⟨le_antisymm (hle.trans hi) hlo,Set.Subset.antisymm hi (Set.Subset.trans hlo hle)⟩

end Rows
end Paper2.Rooted
