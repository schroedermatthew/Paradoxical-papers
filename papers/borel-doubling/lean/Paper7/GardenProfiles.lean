import Paper7.OrchardBase
import Paper7.DistanceTheorem
import Paper7.RecordArrayRoot

/-! # Paper 7, §13.2. The branches used for distances avoid every insertion

The newest letter is stored first. A nonempty profile walk begins by
choosing true and never loses that letter. Only odd all-false words
carry inserted pieces, leaving the original additive bound unchanged. -/

noncomputable section
open Paper7.Barrier Paper7.Threshold Set Function
namespace Paper7.TreeGame.Garden
variable {n : ℕ} {p : EdgeField n} {R : List Bool → Palette n → X n → Prop}

def marked (w : List Bool) := Odd w.length ∧ true ∉ w

theorem below (T : Orchard n p R) (d : X n → ℕ) (hd : GraphDistance turn d)
    (cov : ∀ x, div p x = 0 → 0 < d x) (x : T.Y) :
    heightLabel (T.word x) + 1 ≤ d (T.pt x) := by
  suffices ∀ k, ∀ y : T.Y, d (T.pt y) = k → heightLabel (T.word y) + 1 ≤ k from
    this _ x rfl
  intro k
  induction k with
  | zero =>
    intro y hy
    have := cov _ (T.covered y)
    omega
  | succ k ih =>
    intro y hy
    by_cases h : 0 < heightLabel (T.word y)
    · obtain ⟨i,hi⟩ := hd.closer _ (cov _ (T.covered y))
      obtain ⟨z,hz,le⟩ := T.closed y i h
      have := ih z (by rw [hz];omega)
      omega
    · omega

theorem above (T : Orchard n p R) (d : X n → ℕ) (hd : GraphDistance turn d)
    (K : ℕ) (near : ∀ w y, ¬ marked w → R w 0 y → d y ≤ K)
    (x : T.Y) (hx : T.word x = [] ∨ true ∈ T.word x) :
    d (T.pt x) ≤ heightLabel (T.word x) + 1 + K := by
  suffices ∀ k, ∀ y : T.Y, heightLabel (T.word y) = k →
      (T.word y = [] ∨ true ∈ T.word y) → d (T.pt y) ≤ k + 1 + K from this _ x rfl hx
  intro k
  induction k with
  | zero =>
    intro y hy hh
    have h : ¬marked (T.word y) := by
      rintro ⟨odd,no⟩
      exact hh.elim (fun e => by simp [e] at odd) no
    have := near _ _ h (T.port y hy)
    have := hd.upper 0 (T.pt y)
    omega
  | succ k ih =>
    intro y hy hh
    have hm : true ∈ T.word y := hh.resolve_left fun e => by simp [e,heightLabel] at hy
    have h := ih (T.next y false) (by rw [T.append,heightLabel,hy];omega)
      (.inr (by rw [T.append];exact List.mem_cons_of_mem _ hm))
    have h' := hd.upper (T.child y false) (T.pt y)
    rw [T.step] at h'
    omega

def higher (a : ℕ → ℕ) (j : ℕ) := decide (parityLift a j < parityLift a (j+1))

def travel (T : Orchard n p R) (a : ℕ → ℕ) : ℕ → T.Y
  | 0 => T.root
  | j+1 => T.next (travel T a j) (higher a j)

theorem profile_type (T : Orchard n p R) {a : ℕ → ℕ} (ha : Profile a) (j : ℕ) :
    heightLabel (T.word (travel T a j)) = parityLift a j ∧
      (T.word (travel T a j) = [] ∨ true ∈ T.word (travel T a j)) := by
  induction j with
  | zero => simp [travel,T.empty,heightLabel,parityLift,ha.1]
  | succ j ih =>
    rw [travel,T.append]
    rcases parity_step ha j with up|down
    · rw [show higher a j = true from decide_eq_true (by omega)]
      simp [heightLabel,ih.1,up]
    · rw [show higher a j = false from decide_eq_false (by omega)]
      have ht : true ∈ T.word (travel T a j) := ih.2.resolve_left fun e => by
        have h := ih.1
        rw [e,heightLabel] at h
        omega
      simp [heightLabel,ht,ih.1,down]

def RaysAt (root : X n) (d : X n → ℕ) (B : ℕ) :=
  ∀ a, Profile a → ∃ c : ℕ → Palette n, Injective (prefixPath c) ∧
    ∀ j, let x := (prefixPath c j).foldr turn root
         Paper2.Rooted.Path turn root (prefixPath c j) ∧ c j ∈ (star x).inc ∧
           a j + 1 ≤ d x ∧ d x ≤ a j + B

theorem simultaneous (T : Orchard n p R) (d : X n → ℕ) (hd : GraphDistance turn d)
    (cov : ∀ x, div p x = 0 → 0 < d x)
    (K : ℕ) (near : ∀ w y, ¬marked w → R w 0 y → d y ≤ K) :
    RaysAt (T.pt T.root) d (K+2) := by
  intro a ha
  let y := fun j => T.pt (travel T a j)
  let c := fun j => T.child (travel T a j) (higher a j)
  have act (j) : turn (c j) (y j) = y (j+1) := T.step _ _
  have present (j) : c j ∈ (star (y j)).inc := T.input _ _
  obtain ⟨inj,path⟩ := lift_profile y c present act
  refine ⟨c,inj,fun j => ?_⟩
  have eq : (prefixPath c j).foldr turn (T.pt T.root) = T.pt (travel T a j) := (path j).2
  dsimp only
  rw [eq]
  refine ⟨(path j).1,present j,?_⟩
  obtain ⟨he,hm⟩ := profile_type T ha j
  have lo := below T d hd cov (travel T a j)
  have hi := above T d hd K near _ hm
  rw [he] at lo hi
  unfold parityLift at lo hi
  omega

theorem RaysAt.profiles {x : X n} {d : X n → ℕ} {B : ℕ} (h : RaysAt x d B) :
    ProfilesAt turn d B x := by
  intro a ha
  obtain ⟨c,_,hc⟩ := h a ha
  exact ⟨fun j => (prefixPath c j).foldr turn x,rfl,fun j => ⟨c j,rfl⟩,fun j => (hc j).2.2⟩

end Paper7.TreeGame.Garden
