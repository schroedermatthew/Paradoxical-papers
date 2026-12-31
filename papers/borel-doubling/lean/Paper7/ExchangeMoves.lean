import Paper7.ExchangeBase

/-!
# Paper 7, §15.3. A path system with no improving template is normal

A stationary step can be deleted. A path that meets an opposite
crossing of its own can be shortened by deleting the intervening
loop. For two distinct paths the exchange removes the two crossings.
-/

noncomputable section
open Set Function Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ)
open Paper7.TreeGame.Fine
open scoped Paper7.TreeGame.Fine
namespace Paper7.TreeGame.Exchange

variable {n R : ℕ}

variable {s : Plan n R}

def Terminal (s : Plan n R) := ∀ t z, ¬ Improves s t z

theorem product_mem {b : List (Palette n)} (hb : b.length ≤ R) :
    (b.map generator).prod ∈ products n R := by
  rw [products,Set.Finite.mem_toFinset]
  exact ⟨b,hb,rfl⟩

theorem Terminal.no_single (h : Terminal s) (z : X n) (w : W n R)
    (dest : run w.val z = run (s z).val z)
    (drops : ∀ v, cost v w.val z ≤ cost v (s z).val z)
    (strict : ∃ q ∈ products n R, cost (q • z) w.val z < cost (q • z) (s z).val z) :
    False := by
  apply h ⟨1,s z,s z,w,w⟩ z
  obtain ⟨q,hq,e⟩ := strict
  constructor <;> dsimp only <;> simp only [one_smul]
  · exact fun _ => trivial
  · exact dest
  · exact dest
  · intro g; exact Nat.add_le_add (drops _) (drops _)
  · exact ⟨q,hq,Nat.add_lt_add e e⟩
  · exact ⟨q,hq,Nat.add_lt_add e e⟩

/-- Delete any nonempty loop of repeated rooted types. Its last step
has a departure within R of the source, witnessing a strict cost drop. -/
theorem Terminal.loopless (h : Terminal s) {f : X n → X n} (u : Choice n R f)
    (hu : u.w = s) : u.Loopless := by
  subst s
  intro z a l b hw ne ret
  cases l with
  | nil => contradiction
  | cons i d =>
    have len := (u.w z).property
    rw [hw,List.length_append,List.length_append,List.length_cons] at len
    let w : W n R := ⟨a ++ b,by rw [List.length_append]; omega⟩
    have count (v : X n) : cost v (u.w z).val z =
        cost v w.val z + cost v (i :: d) (run b z) := by
      dsimp only [w]
      rw [hw,cost_append,cost_append,cost_append,run_append,ret]
      omega
    apply h.no_single z w
    · dsimp only [w]
      rw [hw,run_append,run_append,run_append,ret]
    · intro v
      rw [count]
      omega
    · refine ⟨_,product_mem (b := d ++ b) (by rw [List.length_append]; omega),?_⟩
      rw [count,cost]
      have e : run d (run b z) = ((d ++ b).map generator).prod • z := (run_append d b z).symm
      rw [ite_eq_left e]
      omega

theorem Terminal.active (h : Terminal s) (z : X n) (a : List (Palette n)) (i : Palette n)
    (b : List (Palette n)) (hw : (s z).val = a ++ i :: b) : turn i (run b z) ≠ run b z := by
  intro e
  have le := (s z).property
  rw [hw,List.length_append,List.length_cons] at le
  let w : W n R := ⟨a ++ b,by rw [List.length_append]; omega⟩
  apply h.no_single z w
  · dsimp [w]
    rw [hw,run_append,run_append,run_cons,e]
  · intro v
    dsimp [w]
    rw [hw,cost_append,cost_append,run_cons,e,cost]
    omega
  · refine ⟨_,product_mem (b := b) (by omega),?_⟩
    change cost (run b z) (a ++ b) z < cost (run b z) (s z).val z
    rw [hw,cost_append,cost_append,run_cons,e,cost,ite_eq_left rfl]
    omega

private theorem shorter_prefix {a b c d : List (Palette n)} (z v : X n)
    (eq : a ++ b = c ++ d) (le : c.length ≤ a.length) :
    cost v c (run d z) ≤ cost v a (run b z) := by
  induction c generalizing a with
  | nil => exact Nat.zero_le _
  | cons i c ih =>
    cases a with
    | nil => simp at le
    | cons j a =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      have er := congrArg (fun w => run w z) e
      change run (a ++ b) z = run (c ++ d) z at er
      rw [run_append,run_append] at er
      rw [cost,cost,er]
      exact Nat.add_le_add_left (ih e (by simpa using le)) _

theorem Terminal.no_loop (h : Terminal s) (z : X n) (a b c d : List (Palette n))
    (i : Palette n) (h₁ : (s z).val = a ++ i :: b) (h₂ : (s z).val = c ++ i :: d)
    (opp : turn i (run b z) = run d z) (le : c.length ≤ a.length) : False := by
  have eq : turn i (run d z) = run b z := by rw [← opp,invol]
  have len := (s z).property
  rw [h₁,List.length_append,List.length_cons] at len
  let w : W n R := ⟨c ++ b,by rw [List.length_append]; omega⟩
  have hc (v : X n) : cost v c (run b z) ≤ cost v a (turn i (run b z)) := by
    have e := shorter_prefix z v (h₁.symm.trans h₂) le
    rw [run_cons,run_cons,eq] at e
    exact e
  apply h.no_single z w
  · dsimp [w]
    rw [h₂,run_append,run_append,run_cons,eq]
  · intro v
    dsimp [w]
    rw [h₁,cost_append,cost_append,run_cons,cost]
    have := hc v
    omega
  · refine ⟨_,product_mem (b := b) (by omega),?_⟩
    change cost (run b z) (c ++ b) z < cost (run b z) (s z).val z
    rw [h₁,cost_append,cost_append,run_cons,cost,ite_eq_left rfl]
    have := hc (run b z)
    omega

theorem Terminal.normal (h : Terminal s) {f : X n → X n} (u : Choice n R f)
    (hu : u.w = s) : u.NormalAt := by
  subst s
  refine ⟨h.active,?_⟩
  intro z y a b c d i hz hy opp
  have back : turn i (run d y) = run b z := by rw [← opp,invol]
  by_cases e : y = z
  · subst y
    rcases le_total c.length a.length with le|le
    · exact (h.no_loop z a b c d i hz hy opp le).elim
    · exact (h.no_loop z c d a b i hy hz back le).elim
  by_contra! low
  have bl := (u.w z).property
  have dl := (u.w y).property
  rw [hz,List.length_append,List.length_cons] at bl
  rw [hy,List.length_append,List.length_cons] at dl
  let g := ((d.reverse ++ i :: b).map generator).prod
  have eg : g • z = y := by
    change run (d.reverse ++ i :: b) z = y
    rw [run_append,run_cons,opp,run_reverse]
  let l : W n R := ⟨c ++ b,by rw [List.length_append]; omega⟩
  let r : W n R := ⟨a ++ d,by rw [List.length_append]; omega⟩
  have cancel (v : X n) :
      cost v (u.w z).val z + cost v (u.w y).val y =
        cost v l.val z + cost v r.val y +
        (if run b z = v then 1 else 0) + (if run d y = v then 1 else 0) := by
    dsimp only [l,r]
    rw [hz,hy,cost_append,cost_append,cost_append,cost_append,run_cons,run_cons,
      back,opp,cost,cost]
    omega
  apply h ⟨g,u.w z,u.w y,l,r⟩ z
  constructor <;> dsimp only
  · rw [eg]
  · intro he; exact (e (eg.symm.trans he)).elim
  · dsimp only [l]
    rw [eg,hy,run_append,run_append,run_cons,back]
  · dsimp only [r]
    rw [eg,hz,run_append,run_append,run_cons,opp]
  · intro q
    rw [eg,cancel]
    omega
  · refine ⟨_,product_mem (b := b) (by omega),?_⟩
    rw [eg,cancel]
    change _ < _ + (if run b z = run b z then 1 else 0) + _
    rw [ite_eq_left rfl]
    omega
  · refine ⟨_,product_mem (b := d) (by omega),?_⟩
    rw [eg,cancel]
    change _ < _ + (if run d y = run d y then 1 else 0)
    rw [ite_eq_left rfl]
    omega

end Paper7.TreeGame.Exchange
