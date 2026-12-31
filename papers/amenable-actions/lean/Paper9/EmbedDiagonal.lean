import Paper9.EmbedMove

/-! §8.1. Run the first m approximate choices. For each fixed step
the chosen move stabilizes. For two points in one orbit, after they
meet, the remaining steps multiply both accumulated moves on the left
by the same elements. -/

open Filter Topology Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

structure Alignment (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] where
  a : ℕ → X → G
  lc : ∀ n, LC (a n)
  finite : ∀ n, (Set.range (a n)).Finite
  start : ∀ x, a 0 x = 1
  align : ∀ x y, Orbit G x y → ∃ c : G, c • x = y ∧
    ∀ᶠ n in atTop, a n x = a n y * c

theorem move_cont [ContinuousConstSMul G X] {g : X → G} (h : LC g) :
    Continuous (fun x => g x • x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (continuous_const_smul (g x) (T := X)).continuousAt.congr_of_eventuallyEq
  filter_upwards [h x] with y hy
  rw [hy]

namespace Approx
variable (p : Approx G X) (d : Digits X)

def pick (F : Finset G) : G := if h : F.Nonempty then h.choose else 1

theorem pick_mem {F : Finset G} (h : F.Nonempty) : pick F ∈ F := by
  rw [pick,dite_eq_left h]
  exact h.choose_spec

def run (m : ℕ) : ℕ → X → G
  | 0, _ => 1
  | n+1, x =>
    pick (p.best d m n (run m n x • x)) * run m n x

theorem run_lc [ContinuousConstSMul G X] (m n : ℕ) : LC (p.run d m n) := by
  induction n with
  | zero => intro x; exact Eventually.of_forall (fun _ => rfl)
  | succ n ih =>
    intro x
    filter_upwards [ih x,(p.best_lc d m n).comp (move_cont ih) x] with y ha he
    rw [run,run,he,ha]

theorem run_finite (m n : ℕ) : (Set.range (p.run d m n)).Finite := by
  induction n with
  | zero => exact (Set.finite_singleton 1).subset (by rintro _ ⟨x,rfl⟩; rfl)
  | succ n ih =>
    apply ((p.K n).finite_toSet.image2 (· * ·) ih).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(mem_filter.mp (pick_mem (p.best_nonempty d m n (p.run d m n x • x)))).1,
      _,Set.mem_range_self x,rfl⟩

theorem pick_exact (n : ℕ) (x : X) :
    pick (p.exactBest d n x) ∈ p.exactBest d n x := by
  obtain ⟨m,hm⟩ := (p.best_stable d n x).exists
  exact pick_mem (hm ▸ p.best_nonempty d m n x)

theorem canonical (n : ℕ) (x y : X) (h : tail p.s n x y) :
    pick (p.exactBest d n x) • x = pick (p.exactBest d n y) • y := by
  have lower (x y : X) (e : tail p.s n x y) (j : ℕ) :
      d.code j (pick (p.exactBest d n x) • x) ≤ d.code j (pick (p.exactBest d n y) • y) := by
    have et := (mem_filter.mp (p.pick_exact d n y)).2.1
    obtain ⟨g,hg,eq⟩ := p.covers n _ _ (e.trans et)
    rw [← eq]
    exact (mem_filter.mp (p.pick_exact d n x)).2.2 g hg (by rw [eq]; exact e.trans et) j
  exact d.sep _ _ fun i => le_antisymm (lower x y h i) (lower y x h.symm i)

theorem stable (n : ℕ) (x : X) :
    ∃ a : G, tail p.s n x (a • x) ∧ ∀ᶠ m in atTop, p.run d m n x = a := by
  induction n with
  | zero => exact ⟨1,by rw [one_smul]; exact fun _ _ => rfl,Eventually.of_forall fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨a,h,e⟩ := ih
    let b := pick (p.exactBest d n (a • x))
    have hb : tail p.s n (a • x) (b • a • x) := (mem_filter.mp (p.pick_exact d n _)).2.1
    refine ⟨b*a,?_,?_⟩
    · rw [mul_smul]
      exact fun j hj => h.trans hb j (by omega)
    · filter_upwards [e,p.best_stable d n (a • x)] with m he ht
      rw [run,he,ht]

theorem carry {x y : X} {m n : ℕ} {c : G} (hc : c • x = y)
    (e : p.run d m n x = p.run d m n y * c) (k : ℕ) (h : n ≤ k) :
    p.run d m k x = p.run d m k y * c := by
  induction h with
  | refl => exact e
  | step h ih => rw [run,run,ih,mul_smul,hc,mul_assoc]

theorem aligned (x y : X) (h : Orbit G x y) :
    ∃ c : G, c • x = y ∧ ∀ᶠ m in atTop, p.run d m m x = p.run d m m y * c := by
  obtain ⟨n,hn⟩ := p.merge x y h
  obtain ⟨a,ha,ea⟩ := p.stable d n x
  obtain ⟨b,hb,eb⟩ := p.stable d n y
  let r := pick (p.exactBest d n (a • x)) * a
  let t := pick (p.exactBest d n (b • y)) * b
  have eq : r • x = t • y := by
    unfold r t
    rw [mul_smul,mul_smul]
    exact p.canonical d _ _ _ (ha.symm.trans (hn.trans hb))
  have hc : (t⁻¹*r) • x = y := by rw [mul_smul,eq,inv_smul_smul]
  refine ⟨_,hc,?_⟩
  filter_upwards [ea,eb,p.best_stable d n (a • x),p.best_stable d n (b • y),
    eventually_ge_atTop (n+1)] with m ax by' sx sy hm
  refine p.carry d hc (n := n+1) ?_ m hm
  rw [run,run,ax,by',sx,sy]
  exact (mul_inv_cancel_left t r).symm

def alignment [ContinuousConstSMul G X] : Alignment G X where
  a m := p.run d m m
  lc m := p.run_lc d m m
  finite m := p.run_finite d m m
  start _ := rfl
  align := p.aligned d

end Approx
end Paper9.Embed
