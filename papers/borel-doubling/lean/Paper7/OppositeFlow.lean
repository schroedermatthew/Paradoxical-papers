import Paper7.FineCutMoves
import Paper7.TreeTerminal

/-! # Paper 7, §15.1. Signed current and occurrences of directed steps

Keep the actual words of a fixed choice. The unsigned count includes
every occurrence, even a second visit to the same type. The terminal
current is the difference of these counts on the two orientations.
-/

noncomputable section
open Set Function Classical Paper7.Threshold Paper2.Marks
namespace Paper7.TreeGame.Fine

variable {n r : ℕ}

def run (w : List (Palette n)) (z : X n) := (w.map generator).prod • z

@[simp] theorem run_nil (z : X n) : run [] z = z := by simp [run]

@[simp] theorem run_cons (i : Palette n) (w : List (Palette n)) (z : X n) :
    run (i::w) z = turn i (run w z) := by simp [run,mul_smul]

theorem run_append (u v : List (Palette n)) (z : X n) :
    run (u ++ v) z = run u (run v z) := by simp [run,mul_smul]

theorem run_reverse (w : List (Palette n)) (z : X n) : run w.reverse (run w z) = z := by
  induction w with
  | nil => simp
  | cons i w ih => rw [List.reverse_cons,run_append,run_cons,run_cons,run_nil,invol,ih]

def pass : List (Palette n) → (X n → ℤ) → Palette n → X n → ℤ
  | [], _, _, _ => 0
  | c::w, u, i, x => (if c = i then u x else 0) + pass w (u ∘ turn c) i x

theorem pass_nonneg (w : List (Palette n)) (u : X n → ℤ) (hu : ∀ z, 0 ≤ u z)
    (i : Palette n) (x : X n) : 0 ≤ pass w u i x := by
  induction w generalizing u with
  | nil => exact le_rfl
  | cons c w ih =>
    rw [pass]
    exact add_nonneg (by split <;> first | exact hu x | exact le_rfl) (ih _ (fun _ => hu _))

theorem pass_pos (w : List (Palette n)) (u : X n → ℤ) (hu : ∀ z, 0 ≤ u z)
    (i : Palette n) (x : X n) :
    0 < pass w u i x ↔ ∃ z a b, w = a ++ i :: b ∧ 0 < u z ∧ run a.reverse z = x := by
  induction w generalizing u with
  | nil => simp [pass]
  | cons c w ih =>
    rw [pass]
    have hp := pass_nonneg w (u ∘ turn c) (fun _ => hu _) i x
    have tail := ih (u ∘ turn c) (fun _ => hu _)
    constructor
    · intro pos
      by_cases h : 0 < pass w (u ∘ turn c) i x
      · obtain ⟨z,a,b,eq,uz,ez⟩ := tail.mp h
        exact ⟨turn c z,c::a,b,by rw [eq]; rfl,uz,
          by rw [List.reverse_cons,run_append,run_cons,run_nil,invol,ez]⟩
      split at pos
      · rename_i e
        subst c
        exact ⟨x,[],w,rfl,by omega,run_nil x⟩
      omega
    · rintro ⟨z,_|⟨l,a⟩,b,e,uz,ez⟩
      · change c :: w = i :: b at e
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        rw [List.reverse_nil,run_nil] at ez
        subst z
        rw [ite_eq_left rfl]
        omega
      · obtain ⟨rfl,h⟩ := List.cons.inj e
        rw [List.reverse_cons,run_append,run_cons,run_nil] at ez
        have ht := tail.mpr ⟨turn c z,a,b,h,by rw [comp_apply,invol]; exact uz,ez⟩
        exact add_pos_of_nonneg_of_pos (by split <;> first | exact hu _ | exact le_rfl) ht

theorem pass_flow (w : List (Palette n)) (u : X n → ℤ) (t : ℤ)
    (ht : w.length ≤ t) (i : Palette n) (x : X n) :
    flow w u t i x = pass w u i (turn i x) - pass w u i x := by
  induction w generalizing u with
  | nil => simp [flow,pass]
  | cons c w ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at ht
    simp only [flow,Pi.add_apply,edge,pass,ih _ (by omega),
      starts_all (w := w) (t := t) (by omega),starts_all (w := w) (t := t+1) (by omega)]
    by_cases h : c = i
    · subst c
      simp only [ite_true,comp_apply,invol i x]
      omega
    simp [h]

namespace Choice
variable {f : X n → X n} (s : Choice n r f)

/-- A specified input word uses the directed step from x in color i.
The product of the suffix is applied first. -/
def Uses (i : Palette n) (x : X n) :=
  ∃ (z : X n) (a b : List (Palette n)), (s.w z).val = a ++ i :: b ∧
    (b.map generator).prod • z = x

def traffic (i : Palette n) (x : X n) :=
  ∑ a, pass (s.routes.word a) (s.routes.src a) i x

theorem traffic_ne (i : Palette n) (x : X n) :
    0 < s.traffic i x ↔ s.Uses i x := by
  let c := fun a => pass (s.routes.word a) (s.routes.src a) i x
  have nn (a) : 0 ≤ c a := pass_nonneg _ _ (fun z => (s.routes.bit a z).1) _ _
  have ex : 0 < s.traffic i x ↔ ∃ a, 0 < c a := by
    constructor
    · intro hp
      by_contra! h
      have e : s.traffic i x = 0 := Finset.sum_eq_zero fun a _ => le_antisymm (h a) (nn a)
      omega
    · rintro ⟨a,h⟩
      exact h.trans_le (Finset.single_le_sum (f := c) (fun b _ => nn b) (Finset.mem_univ a))
  rw [ex]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨z,b,d,e,hz,ex⟩ := (pass_pos _ _ (fun z => (s.routes.bit a z).1) _ _).mp h
    have ez : s.w z = a := by
      change 0 < (if s.w z = a then (1 : ℤ) else 0) at hz
      split at hz
      · assumption
      omega
    refine ⟨z,d.reverse,b.reverse,?_,ex⟩
    change a.val.reverse = b ++ i :: d at e
    rw [ez,← List.reverse_reverse a.val,e]
    simp [List.reverse_cons]
  · rintro ⟨z,a,b,e,h⟩
    refine ⟨s.w z,(pass_pos _ _ (fun x => (s.routes.bit (s.w z) x).1) _ _).mpr
      ⟨z,b.reverse,a.reverse,?_,?_,?_⟩⟩
    · change (s.w z).val.reverse = _
      simp [e,List.reverse_cons]
    · simp [routes]
    · rw [List.reverse_reverse]; exact h

theorem net_pos (i : Palette n) (x : X n) (no : ¬ (s.Uses i x ∧ s.Uses i (turn i x))) :
    0 < s.routes.net s.routes.R i x ↔ s.Uses i (turn i x) := by
  have eq : s.routes.net s.routes.R i x =
      s.traffic i (turn i x) - s.traffic i x := by
    unfold Routes.net traffic
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ =>
      pass_flow _ _ _ (by exact_mod_cast s.routes.le_R a) i x
  have nn : 0 ≤ s.traffic i x :=
    Finset.sum_nonneg fun a _ => pass_nonneg _ _ (fun z => (s.routes.bit a z).1) _ _
  rw [← s.traffic_ne,← s.traffic_ne] at no
  rw [eq,← s.traffic_ne]
  omega

theorem div_indicator (hi : Injective f) (x : X n) :
    div (s.routes.net s.routes.R) x = if x ∈ range f then 0 else 1 := by
  rw [Routes.div_net,s.one_start]
  have h := s.at_most_one_end hi x
  let c (a : Word n r) := ends (s.routes.word a) (s.routes.src a) x
  have eq (a) : c a = if s.w (walk turn a.val.reverse x) = a then 1 else 0 := by
    unfold c
    rw [ends_at]
    rfl
  have nn (a) : 0 ≤ c a := by rw [eq]; split <;> omega
  split
  · rename_i hx
    obtain ⟨z,hz⟩ := hx
    have back : walk turn (s.w z).val.reverse x = z := by
      rw [← hz,← s.move,← smul_word]
      exact run_reverse _ _
    have pos : 1 ≤ s.routes.arrivals x := by
      have b := Finset.single_le_sum (f := c) (fun a _ => nn a) (Finset.mem_univ (s.w z))
      rw [eq,back,ite_eq_left rfl] at b
      exact b
    omega
  · rename_i miss
    have zero : s.routes.arrivals x = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      change c a = 0
      rw [eq]
      apply ite_eq_right
      intro he
      apply miss
      exact ⟨_,by rw [← s.move,he,undo]⟩
    omega

end Choice
end Paper7.TreeGame.Fine
