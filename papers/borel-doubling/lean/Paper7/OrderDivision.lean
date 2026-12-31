import Paper7.OrderRows

/-!
# Paper 7, §8.4. Diameter-controlled Borel divisions

Use the final suffix of a list ordered by decreasing depth. The only property
of the order needed is that every strictly shorter word of the pool is kept
whenever a longer one is kept. Thus every surviving vertex retains every
ancestor up to the top.
-/

noncomputable section
open Classical

namespace Paper7.Ordering
open Cells

variable {I X : Type*} {k : ℕ}

namespace Division

def Retains (S T : Pool I) (r : ℕ) :=
  T ⊆ S ∧ T.card = r ∧ ∀ w ∈ T, ∀ v ∈ S, v.length < w.length → v ∈ T

theorem retain (S : Pool I) (r : ℕ) (hr : r ≤ S.card) : ∃ T, Retains S T r := by
  induction r with
  | zero => exact ⟨∅,by simp [Retains]⟩
  | succ r ih =>
    obtain ⟨T,hs,hc,hm⟩ := ih (by omega)
    have hpos : 0 < (S \ T).card := by
      rw [Finset.card_sdiff_of_subset hs]
      omega
    obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image (S \ T) List.length
      (Finset.card_pos.mp hpos)
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hw
    refine ⟨insert w T,Finset.insert_subset hw hs,by rw [Finset.card_insert_of_notMem hn,hc],?_⟩
    intro u hu v hv h
    rcases Finset.mem_insert.mp hu with rfl | ht
    · have hh : v ∈ T := by
        by_contra hx
        exact h.not_ge (hmin v (Finset.mem_sdiff.mpr ⟨hv,hx⟩))
      exact Finset.mem_insert_of_mem hh
    · exact Finset.mem_insert_of_mem (hm _ ht _ hv h)

def suffix (k : ℕ) (S : Pool I) := (retain S (S.card % k) (Nat.mod_le _ _)).choose

theorem spec (k : ℕ) (S : Pool I) : Retains S (suffix k S) (S.card % k) :=
  (retain S (S.card % k) (Nat.mod_le _ _)).choose_spec

def Full (S : Pool I) : Prop := ∀ w ∈ S, ∀ i : ℕ, w.take i ∈ S

theorem collect_full {C : Finset I} {A : I → Pool I}
    (h : ∀ i ∈ C, Full (A i)) : Full (collect C A) := by
  rintro (_|⟨i,w⟩) hw (_|n)
  · simp
  · simp
  · simp
  obtain ⟨hi,hwi⟩ := cons_collect.mp hw
  exact cons_collect.mpr ⟨hi,h i hi w hwi n⟩

theorem retain_full {S : Pool I} (h : Full S) : Full (suffix k S) := by
  intro w hw n
  by_cases hle : w.length ≤ n
  · rwa [List.take_of_length_le hle]
  exact (spec k S).2.2 _ hw _ (h w ((spec k S).1 hw) n)
    (by rw [List.length_take]; omega)

theorem height {S : Pool I} (h : Full S) (hc : S.card < k) (w : List I) (hw : w ∈ S) :
    w.length + 1 ≤ k - 1 := by
  let T := (Finset.range (w.length+1)).image (fun i => w.take i)
  have hs : T ⊆ S := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact h w hw i
  have ht : T.card = w.length + 1 := by
    unfold T
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    simp only [Finset.mem_coe,Finset.mem_range] at hi hj
    have := congrArg List.length he
    simp only [List.length_take] at this
    omega
  have := Finset.card_le_card hs
  omega

def rule (I : Type*) (k : ℕ) (hk : 2 ≤ k) : Rule I where
  send := suffix k
  sub S := (spec k S).1
  inv S := Full S ∧ S.card < k
  step _ _ h :=
    ⟨retain_full (collect_full (fun i hi => (h i hi).1)),
      (spec k _).2.1.trans_lt (Nat.mod_lt _ (by omega))⟩
  fuel := k
  bound _ h w hw := by have := height h.1 h.2 w hw; omega

theorem divisible (S : Pool I) : k ∣ (S \ suffix k S).card := by
  rw [Finset.card_sdiff_of_subset (spec k S).1,(spec k S).2.1]
  exact Nat.dvd_sub_mod _

theorem descent (w : List I) : Steps Child w.length [] w := by
  induction w using List.reverseRecOn with
  | nil => exact .stay _
  | append_singleton u i ih =>
    exact ih.join (.edge ⟨i,rfl⟩) (by simp)

end Division

variable [MeasurableSpace X]

def Diameter (R : X → X → Prop) (b : ℕ) (L : Rows X k) : Prop :=
  ∀ x i j, Steps R b (L.row x i) (L.row x j)

theorem Forest.division_preserves {Y : Type*} [Fintype I] (F : Forest I X) {R : X → X → Prop}
    (hg : ∀ i x, Steps R 1 x (F.g i x)) (hk : 2 ≤ k)
    (c : X → Y) (hc : ∀ x, c (F.up x) = c x) :
    ∃ L : Rows X k, Diameter R (2*(k-1)) L ∧ ∀ x i, c (L.row x i) = c x := by
  let D := Division.rule I k hk
  let E := F.emission D
  have hdepth (x) (w) (hw : w ∈ E.cell x) : w.length ≤ k-1 := by
    have hs : w ∈ F.raw D x := (Finset.mem_sdiff.mp hw).1
    rw [F.raw_eq D x] at hs
    cases w with
    | nil => simp
    | cons i w =>
      have h : Division.Full (D.send (F.raw D ((F.g i).symm x))) ∧
          (D.send (F.raw D ((F.g i).symm x))).card < k := F.invariant D _
      exact Division.height h.1 h.2 w (cons_collect.mp hs).2
  let B : Emission.Listing E k := {
    order := Finset.toList
    cover := fun _ => Finset.toList_toFinset _
    unique := fun _ => Finset.nodup_toList _
    dvd := fun x => Division.divisible (F.raw D x)
    pos := by omega
    inverse := F.back }
  have keep (x) (w) (hw : w ∈ E.cell x) : c (read F.g x w) = c x := by
    have fixed (n : ℕ) (y) : c (F.up^[n] y) = c y := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',hc,ih]
    have h := (F.path D w x (Finset.mem_sdiff.mp hw).1).1
    exact (fixed w.length _).symm.trans (congrArg c h)
  refine ⟨B.rows,fun x i j => ?_,fun x i => ?_⟩
  case refine_2 =>
    have h := keep _ _ (E.here x)
    rw [E.returns] at h
    exact (keep _ _ (B.point_mem x i)).trans h.symm
  change Steps R _ (read F.g _ (B.point x i)) (read F.g _ (B.point x j))
  apply read_steps F.g hg
  have hi := hdepth _ _ (B.point_mem x i)
  have hj := hdepth _ _ (B.point_mem x j)
  exact (Division.descent _).rev.join (Division.descent _) (by omega)

theorem Forest.division [Fintype I] (F : Forest I X) {R : X → X → Prop}
    (hg : ∀ i x, Steps R 1 x (F.g i x)) (hk : 2 ≤ k) :
    ∃ L : Rows X k, Diameter R (2*(k-1)) L := by
  obtain ⟨L,hd,_⟩ := F.division_preserves hg hk (fun _ => ()) (fun _ => rfl)
  exact ⟨L,hd⟩

end Paper7.Ordering
