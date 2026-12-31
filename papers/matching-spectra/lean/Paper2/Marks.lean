import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Choose

/-! Appendix A.2. Borel marking on an abstract space of rigid rooted types.
A move is extended by the identity where it is illegal. Words act right to left.
The mark at a vertex is read at any word taking the root to that vertex. -/

namespace Paper2.Marks

variable {P I : Type*} (τ : I → P → P)

def walk (w : List I) (x : P) : P := w.foldr τ x

theorem walk_append (w v : List I) (x : P) :
    walk τ (w ++ v) x = walk τ w (walk τ v x) :=
  List.foldr_append

/-- Punctured closed ball. -/
def near (j : ℕ) (x : P) : Set P :=
  {y | y ≠ x ∧ ∃ w, w.length ≤ j ∧ walk τ w x = y}

variable {τ}

theorem near_symm (hi : ∀ i, Function.Involutive (τ i)) {j : ℕ} {x y : P}
    (h : y ∈ near τ j x) : x ∈ near τ j y := by
  rcases h with ⟨hne, w, hw, rfl⟩
  refine ⟨hne.symm, w.reverse, by simpa using hw, ?_⟩
  clear hne hw
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, walk_append]
    change walk τ w.reverse (τ i (τ i (walk τ w x))) = x
    rw [hi i, ih]

section Borel

variable [MeasurableSpace P]

theorem measurable_walk (hm : ∀ i, Measurable (τ i)) (w : List I) :
    Measurable (walk τ w) := by
  induction w with
  | nil => exact measurable_id
  | cons i _ ih => exact (hm i).comp ih

variable [Countable I] [MeasurableSpace.CountablySeparated P]

/-- The neighbor test is a countable union of Borel word tests. -/
theorem measurable_hit (hm : ∀ i, Measurable (τ i)) (j : ℕ) {S : Set P}
    (hS : MeasurableSet S) : MeasurableSet {x | ∃ y ∈ near τ j x, y ∈ S} := by
  obtain ⟨code, hc, inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated P
  have he : {x | ∃ y ∈ near τ j x, y ∈ S} =
      ⋃ w : List I, ⋃ _ : w.length ≤ j,
        {x | code (walk τ w x) = code x}ᶜ ∩ (walk τ w ⁻¹' S) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_preimage, inj.eq_iff, exists_prop]
    constructor
    · rintro ⟨_, ⟨hne,w,hw,rfl⟩,hy⟩
      exact ⟨w,hw,hne,hy⟩
    · rintro ⟨w,hw,hne,hy⟩
      exact ⟨_,⟨hne,w,hw,rfl⟩,hy⟩
  rw [he]
  exact MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ =>
    (measurableSet_eq_fun (hc.comp (measurable_walk hm w)) hc).compl.inter
      (measurable_walk hm w hS)

/-- Enumerate binary cylinders, retaining only their isolated points for the
radius under consideration. The first successful cylinder gives a countable color. -/
theorem prefix_rank (hm : ∀ i, Measurable (τ i)) (j : ℕ)
    (hf : ∀ x, (near τ j x).Finite) :
    ∃ r : P → ℕ, (∀ n, MeasurableSet {x | r x = n}) ∧
      ∀ x y, y ∈ near τ j x → r x ≠ r y := by
  classical
  obtain ⟨code, hc, inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated P
  obtain ⟨e, he⟩ := exists_surjective_nat (List Bool)
  let B (l : List Bool) : Set P :=
    ⋂ k, ⋂ _ : k < l.length, {x | code x k = l.getD k false}
  have hB (l) : MeasurableSet (B l) :=
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((measurable_pi_apply k).comp hc) measurable_const
  let C (n : ℕ) := B (e n) \ {x | ∃ y ∈ near τ j x, y ∈ B (e n)}
  have hC (n) : MeasurableSet (C n) :=
    (hB _).diff (measurable_hit hm j (hB _))
  have cover (x : P) : ∃ n, x ∈ C n := by
    have hs (y : P) : ∃ k, y ≠ x → code y k ≠ code x k := by
      by_cases h : y = x
      · exact ⟨0, fun h' => absurd h h'⟩
      obtain ⟨k,hk⟩ := Function.ne_iff.mp (inj.ne h)
      exact ⟨k, fun _ => hk⟩
    choose k hk using hs
    let n := (hf x).toFinset.sup k + 1
    let l := (List.range n).map (code x)
    obtain ⟨m, hm'⟩ := he l
    have hl : l.length = n := by simp [l]
    have hx : x ∈ B l := by
      simp only [B, Set.mem_iInter, Set.mem_ofPred_eq, hl]
      intro i hi
      rw [List.getD_eq_getElem _ _ (by rwa [hl])]
      simp [l]
    refine ⟨m, ?_⟩
    unfold C
    rw [hm']
    refine ⟨hx, ?_⟩
    rintro ⟨y, hy, hy'⟩
    have lt : k y < l.length := by
      rw [hl]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := k) ((hf x).mem_toFinset.mpr hy))
    simp only [B, Set.mem_iInter, Set.mem_ofPred_eq] at hx hy'
    exact hk y hy.1 ((hy' _ lt).trans (hx _ lt).symm)
  let r (x) := Nat.find (cover x)
  have hr (x) : x ∈ C (r x) := Nat.find_spec (cover x)
  refine ⟨r, ?_, ?_⟩
  · intro n
    have eq : {x | r x = n} = C n \ ⋃ m, ⋃ _ : m < n, C m := by
      ext x
      simp [r, Nat.find_eq_iff]
    rw [eq]
    exact (hC n).diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hC _)
  · intro x y hxy heq
    have hy := hr y
    rw [← heq] at hy
    exact (hr x).2 ⟨y,hxy,hy.1⟩

/-- Each stage recolors one independent class. It is safe to avoid all
current neighbor colors, including provisional ones at the later classes. -/
theorem greedy (hm : ∀ i, Measurable (τ i)) (hi : ∀ i, Function.Involutive (τ i))
    (j m : ℕ) (hf : ∀ x, (near τ j x).Finite) (hb : ∀ x, (near τ j x).ncard ≤ m) :
    ∃ g : P → Fin (m + 1), Measurable g ∧ ∀ x y, y ∈ near τ j x → g x ≠ g y := by
  classical
  obtain ⟨r, hr, sep⟩ := prefix_rank hm j hf
  let F (a : P → Fin (m+1)) (x : P) := a '' near τ j x
  have hF (a : P → Fin (m+1)) (ha : Measurable a) : Measurable (F a) := by
    apply measurable_set_iff.mpr
    intro c
    apply measurableSet_setOfPred.mp
    exact measurable_hit hm j (ha (measurableSet_singleton c))
  let pick (S : Set (Fin (m+1))) : Fin (m+1) :=
    if h : ∃ c, c ∉ S then h.choose else 0
  have hp (a : P → Fin (m+1)) (x : P) : pick (F a x) ∉ F a x := by
    have ex : ∃ c, c ∉ F a x := by
      by_contra! h
      have b : (F a x).ncard ≤ m := (Set.ncard_image_le (hf x)).trans (hb x)
      rw [Set.eq_univ_of_forall h, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin] at b
      omega
    unfold pick
    rw [dite_eq_left ex]
    exact ex.choose_spec
  let f : ℕ → P → Fin (m+1) := Nat.rec (motive := fun _ => P → Fin (m+1))
    (fun _ => 0) fun n a x => if r x = n then pick (F a x) else a x
  have step (n : ℕ) (x : P) : f (n+1) x =
      if r x = n then pick (F (f n) x) else f n x := rfl
  have hm' (n) : Measurable (f n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact Measurable.ite (hr n) ((measurable_of_countable pick).comp (hF _ ih)) ih
  let g (x) := f (r x + 1) x
  have stable (x : P) (n : ℕ) (h : r x < n) : f n x = g x := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : r x = n
      · simp only [g, e]
      · rw [step, ite_eq_right e, ih (by omega)]
  have later (x y : P) (h : y ∈ near τ j x) (lt : r y < r x) : g x ≠ g y := by
    change f (r x + 1) x ≠ _
    rw [step, ite_eq_left rfl]
    exact fun e => hp (f (r x)) x ⟨y, h, (stable y _ lt).trans e.symm⟩
  refine ⟨g, ?_, fun x y h => ?_⟩
  · intro S hS
    have eq : g ⁻¹' S = ⋃ n, {x | r x = n} ∩ (f (n+1) ⁻¹' S) := by
      ext x
      simp [g]
    rw [eq]
    exact MeasurableSet.iUnion fun n => (hr n).inter (hm' (n+1) hS)
  · rcases (sep x y h).lt_or_gt with lt | lt
    · exact (later y x (near_symm hi h) lt).symm
    · exact later x y h lt

end Borel

private theorem finite_union_bound {s : Set P} (hs : s.Finite) (B : P → Set P)
    (m : ℕ) (hb : ∀ x ∈ s, (B x).Finite ∧ (B x).ncard ≤ m) :
    (⋃ x ∈ s, B x).Finite ∧ (⋃ x ∈ s, B x).ncard ≤ s.ncard * m := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha hs ih =>
    obtain ⟨hf, he⟩ := hb a (Set.mem_insert _ _)
    obtain ⟨hf', he'⟩ := ih (fun x hx => hb x (Set.mem_insert_of_mem _ hx))
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem ha hs, Nat.add_mul, one_mul, add_comm]
    exact ⟨hf.union hf', (Set.ncard_union_le _ _).trans (Nat.add_le_add he he')⟩

/-- The finite degree estimate for distance colorings. Each vertex of
a nonzero sphere has a predecessor in the preceding closed ball. -/
theorem degree_bound (hi : ∀ i, Function.Involutive (τ i)) {d : ℕ}
    (hd : ∀ x, (near τ 1 x).Finite ∧ (near τ 1 x).ncard ≤ d)
    (x : P) (j : ℕ) : (near τ j x).Finite ∧
      (near τ j x).ncard ≤ d * ∑ l ∈ Finset.range j, (d-1)^l := by
  let D (n : ℕ) : Set P := {y | ∃ w, w.length ≤ n ∧ walk τ w x = y}
  let S (n : ℕ) := D (n+1) \ D n
  have mem (n) : x ∈ D n := ⟨[], Nat.zero_le _, rfl⟩
  have zero : D 0 = {x} := by
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      rfl
    · rintro rfl
      exact mem 0
  have mono (n) : D n ⊆ D (n+1) := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨w,hw.trans (Nat.le_succ _),rfl⟩
  have parent (n) (z : P) (hz : z ∈ S n) :
      ∃ y ∈ D n, z ∈ near τ 1 y ∧ (y ∉ D (n-1) ∨ n = 0) := by
    obtain ⟨⟨w,hw,rfl⟩,hz⟩ := hz
    cases w with
    | nil => exact (hz (mem n)).elim
    | cons i w =>
      have hy : walk τ w x ∈ D n := ⟨w,Nat.le_of_succ_le_succ hw,rfl⟩
      refine ⟨_,hy,⟨fun eq => hz (eq.symm ▸ hy),[i],le_rfl,rfl⟩,?_⟩
      by_cases he : n = 0
      · exact Or.inr he
      left
      rintro ⟨v,hv,eq⟩
      exact hz ⟨i::v, by simp only [List.length_cons]; omega, congrArg (τ i) eq⟩
  have shell (n : ℕ) : (S n).Finite ∧ (S n).ncard ≤ d * (d-1)^n := by
    induction n with
    | zero =>
      have e : S 0 = near τ 1 x := by
        unfold S
        rw [zero]
        ext y
        exact and_comm
      rw [e, pow_zero, mul_one]
      exact hd x
    | succ n ih =>
      let B (y : P) := near τ 1 y \ D n
      have sub : S (n+1) ⊆ ⋃ y ∈ S n, B y := by
        intro z hz
        obtain ⟨y,hy,he,hp⟩ := parent (n+1) z hz
        have h : y ∈ S n := ⟨hy,hp.resolve_right (Nat.succ_ne_zero _)⟩
        exact Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨h,he,fun hz' => hz.2 (mono n hz')⟩⟩
      have bound (y) (hy : y ∈ S n) : (B y).Finite ∧ (B y).ncard ≤ d - 1 := by
        obtain ⟨p,hp,he,_⟩ := parent n y hy
        have ht : B y ⊆ near τ 1 y \ {p} :=
          fun z hz => ⟨hz.1, fun ez => hz.2 ((show z = p from ez).symm ▸ hp)⟩
        refine ⟨(hd y).1.sdiff, (Set.ncard_le_ncard ht (hd y).1.sdiff).trans ?_⟩
        rw [Set.ncard_sdiff_singleton_of_mem (near_symm hi he)]
        exact Nat.sub_le_sub_right (hd y).2 _
      obtain ⟨hf,he⟩ := finite_union_bound ih.1 B _ bound
      rw [pow_succ, ← mul_assoc]
      exact ⟨hf.subset sub, (Set.ncard_le_ncard sub hf).trans
        (he.trans (Nat.mul_le_mul_right _ ih.2))⟩
  induction j with
  | zero =>
    have h : near τ 0 x = ∅ := by
      ext y
      change (y ≠ x ∧ y ∈ D 0) ↔ False
      simp [zero]
    simp [h]
  | succ j ih =>
    have sub : near τ (j+1) x ⊆ near τ j x ∪ S j := by
      intro y hy
      by_cases h : y ∈ D j
      · exact Or.inl ⟨hy.1,h⟩
      · exact Or.inr ⟨hy.2,h⟩
    have hf := ih.1.union (shell j).1
    rw [Finset.sum_range_succ, mul_add]
    exact ⟨hf.subset sub, (Set.ncard_le_ncard sub hf).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add ih.2 (shell j).2))⟩


/-- The palette of Appendix A.2. The extra zeroth coordinate is a singleton. -/
abbrev Palette (d j : ℕ) := Fin (d * (∑ l ∈ Finset.range j, (d-1)^l) + 1)

/-- Marked rooted types in word coordinates. Two words describing the
same vertex give the same marks. Distinct vertices within radius j differ
in coordinate j. On rigid trees vertices are identified by rooted type. -/
def Marked (τ : I → P → P) (d : ℕ) :=
  {z : P × (List I → ∀ j, Palette d j) //
    (∀ w v, walk τ w z.1 = walk τ v z.1 → z.2 w = z.2 v) ∧
    ∀ w v j, walk τ v z.1 ∈ near τ j (walk τ w z.1) → z.2 w j ≠ z.2 v j}

variable {d : ℕ}

instance [MeasurableSpace P] : MeasurableSpace (Marked τ d) := by
  unfold Marked
  infer_instance

def reroot (i : I) (z : Marked τ d) : Marked τ d :=
  ⟨(τ i z.val.1, fun w => z.val.2 (w ++ [i])), by
    constructor
    · intro w v h
      exact z.property.1 _ _ (by rw [walk_append, walk_append]; exact h)
    · intro w v j h
      exact z.property.2 _ _ _ (by rw [walk_append, walk_append]; exact h)⟩

theorem measurable_reroot [MeasurableSpace P] (i : I) (hm : Measurable (τ i)) :
    Measurable (reroot (τ := τ) (d := d) i) := by
  have hv : Measurable (fun z : Marked τ d => z.val) := measurable_subtypeVal
  have hf : Measurable (fun z : Marked τ d => fun w => z.val.2 (w ++ [i])) :=
    measurable_pi_iff.mpr fun w => (measurable_pi_apply (w ++ [i])).comp hv.snd
  exact ((hm.comp hv.fst).prodMk hf).subtype_mk

theorem involutive_reroot (i : I) (hi : Function.Involutive (τ i)) :
    Function.Involutive (reroot (τ := τ) (d := d) i) := by
  intro z
  apply Subtype.ext
  refine Prod.ext (hi _) (funext fun w => ?_)
  change z.val.2 ((w ++ [i]) ++ [i]) = z.val.2 w
  apply z.property.1
  rw [walk_append, walk_append]
  exact congrArg (walk τ w) (hi z.val.1)

/-- The word-coordinate formulation of Lemma A.2 with totalized moves. -/
theorem exists_marking [MeasurableSpace P] [MeasurableSpace.CountablySeparated P]
    [Countable I] (hm : ∀ i, Measurable (τ i)) (hi : ∀ i, Function.Involutive (τ i))
    (hd : ∀ x, (near τ 1 x).Finite ∧ (near τ 1 x).ncard ≤ d) :
    ∃ ι : P → Marked τ d, Measurable ι ∧ (∀ x, (ι x).val.1 = x) ∧
      ∀ i x, ι (τ i x) = reroot i (ι x) := by
  have cols (j : ℕ) : ∃ c : P → Palette d j, Measurable c ∧
      ∀ x y, y ∈ near τ j x → c x ≠ c y :=
    greedy hm hi j _ (fun x => (degree_bound hi hd x j).1)
      (fun x => (degree_bound hi hd x j).2)
  choose c hc good using cols
  let f (x : P) (w : List I) (j : ℕ) := c j (walk τ w x)
  let ι (x : P) : Marked τ d :=
    ⟨(x,f x), fun w v h => funext fun j => congrArg (c j) h,
      fun _ _ j h => good j _ _ h⟩
  refine ⟨ι, ?_, fun _ => rfl, ?_⟩
  · have hf : Measurable f := measurable_pi_iff.mpr fun w =>
      measurable_pi_iff.mpr fun j => (hc j).comp (measurable_walk hm w)
    exact (measurable_id.prodMk hf).subtype_mk
  · intro i x
    apply Subtype.ext
    refine Prod.ext rfl (funext fun w => funext fun j => ?_)
    change c j (walk τ w (τ i x)) = c j (walk τ (w ++ [i]) x)
    rw [walk_append]
    rfl

/-- The legal moves on rigid types. Each present color gives a partial
Borel involution. The degree bound counts legal colors. -/
structure Moves (I P : Type*) [MeasurableSpace P] (d : ℕ) where
  dom : I → Set P
  step : ∀ i, dom i → dom i
  legal : ∀ i, MeasurableSet (dom i)
  borel : ∀ i, Measurable (step i)
  inv : ∀ i, Function.Involutive (step i)
  bound : ∀ x, {i | x ∈ dom i}.ncard ≤ d

namespace Moves

variable [MeasurableSpace P] (M : Moves I P d)

open Classical in
noncomputable def total (i : I) (x : P) : P :=
  if h : x ∈ M.dom i then (M.step i ⟨x,h⟩).val else x

open Classical in
theorem measurable_total (i : I) : Measurable (M.total i) :=
  Measurable.dite (measurable_subtypeVal.comp (M.borel i))
    measurable_subtypeVal (M.legal i)

theorem total_on (i : I) (x : M.dom i) : M.total i x = (M.step i x).val := by
  simp [total, x.property]

theorem inv_total (i : I) : Function.Involutive (M.total i) := by
  intro x
  by_cases h : x ∈ M.dom i
  · change M.total i (M.total i (⟨x,h⟩ : M.dom i)) = x
    rw [M.total_on, M.total_on, M.inv i]
  · simp [total,h]

theorem degree [Finite I] (x : P) :
    (near M.total 1 x).Finite ∧ (near M.total 1 x).ncard ≤ d := by
  have hf : {i | x ∈ M.dom i}.Finite := Set.toFinite _
  have sub : near M.total 1 x ⊆ (fun i => M.total i x) '' {i | x ∈ M.dom i} := by
    rintro _ ⟨hne,w,hw,rfl⟩
    cases w with
    | nil => exact (hne rfl).elim
    | cons i w =>
      have : w = [] := by simpa using hw
      subst w
      refine ⟨i, ?_, rfl⟩
      by_contra h
      exact hne (show M.total i x = x by simp [total, show x ∉ M.dom i from h])
  have hi := hf.image (fun i => M.total i x)
  exact ⟨hi.subset sub, (Set.ncard_le_ncard sub hi).trans
    ((Set.ncard_image_le hf).trans (M.bound x))⟩

/-- **Lemma A.2** for a finite alphabet of Borel partial rerooting maps
on the rigid rooted types, equipped with their countably separating codes. -/
theorem exists_iota [Finite I] [MeasurableSpace.CountablySeparated P] :
    ∃ ι : P → Marked M.total d, Measurable ι ∧ (∀ x, (ι x).val.1 = x) ∧
      ∀ i (x : M.dom i), ι (M.step i x) = reroot i (ι x) := by
  obtain ⟨ι, hm, hf, he⟩ := exists_marking M.measurable_total M.inv_total M.degree
  exact ⟨ι,hm,hf,fun i x => (congrArg ι (M.total_on i x).symm).trans (he i x)⟩

end Moves

end Paper2.Marks
