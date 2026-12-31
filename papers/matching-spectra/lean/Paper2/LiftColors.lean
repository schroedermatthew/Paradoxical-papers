import Paper2.OldFragment
import Paper2.FiniteColoring

/-! §6.2. Use a finite factor for each marking index. Only paths shorter
than the chosen bound must be separated in that factor. -/
noncomputable section
open Classical
namespace Paper2.Rooted.Scheme
open Marks
variable {S K I P : Type} {d n : ℕ} {M : Menu S K I d}
  (A : Scheme M P) (g : M.tags ↪ Fin n) (F : Motion n)

theorem live_tree (x : P × F.X) (w : List M.tags) (hl : Live (A.act g F) x w) :
    Live M.rules.turn (A.tree g F x) w := by
  induction w with
  | nil => trivial
  | cons i w ih =>
    refine ⟨ih hl.1,(M.rules.turn_ne_iff _ _).mpr ?_⟩
    rw [← map_walk (A.tree_step g F)]
    exact by_contra fun h => hl.2 (ite_eq_right h)

theorem separated (j : ℕ) (x y : P × F.X) (h : y ∈ near (A.act g F) j x) :
    F.cut j y.2 ≠ F.cut j x.2 := by
  obtain ⟨hne,u,hu,rfl⟩ := h
  obtain ⟨v,hv,hp,he⟩ := reduce_walk (A.inv g F) x u
  have hn : v ≠ [] := by rintro rfl; exact hne he.symm
  rw [← he,A.follow g F x v (A.live_tree g F x v hp.1)]
  exact F.sep j _ (by simpa using hn) (by simpa using hv.trans hu)
    ((List.isChain_map _).mpr (hp.2.imp fun _ _ h e => h (g.injective e))) x.2

variable [Finite P] [Finite S] [TopologicalSpace P] [DiscreteTopology P]

theorem color (j : ℕ) (on : P → Prop) (l : P → Palette d j)
    (hp : ∀ x y : P × F.X, y ∈ near (A.act g F) j x → on x.1 → on y.1 → l x.1 ≠ l y.1) :
    ∃ c : P × F.X → Palette d j, Continuous c ∧
      (∀ x y, y ∈ near (A.act g F) j x → c x ≠ c y) ∧ ∀ x, on x.1 → c x = l x.1 := by
  let π : P × F.X → P × F.Y j := fun x => (x.1,F.cut j x.2)
  let σ (k : M.tags) (y : P × F.Y j) :=
    if M.rules.has (A.label y.1) k then (A.perm k y.1,F.gen j (g k) y.2) else y
  have hc : IsLocallyConstant π := by
    let : TopologicalSpace (F.Y j) := ⊥
    let : DiscreteTopology (F.Y j) := discreteTopology_bot _
    exact (IsLocallyConstant.iff_continuous _).mpr
      (continuous_fst.prodMk ((F.lc j).continuous.comp continuous_snd))
  have hs : Function.Surjective π := by
    rintro ⟨p,y⟩
    obtain ⟨x,hx⟩ := F.onto j y
    exact ⟨(p,x),Prod.ext rfl hx⟩
  have he (i : M.tags) (x : P × F.X) : π (A.act g F i x) = σ i (π x) := by
    by_cases h : M.rules.has (A.label x.1) i
    · simp only [π,act,σ,ite_eq_left h,F.factor]
    · simp only [π,act,σ,ite_eq_right h]
  have hi (i) : Function.Involutive (σ i) := by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    rw [← he,← he,A.inv g F i x]
  have hd (x : P × F.Y j) : (near σ 1 x).Finite ∧ (near σ 1 x).ncard ≤ d := by
    let U := {k | M.rules.has (A.label x.1) k}
    have h : near σ 1 x ⊆ (fun k => σ k x) '' U := by
      rintro _ ⟨hne,w,hw,rfl⟩
      cases w with
      | nil => exact (hne rfl).elim
      | cons k w =>
        have e : w = [] := by simpa using hw
        subst w
        exact ⟨k,by_contra (fun h => hne (show σ k x = x from ite_eq_right h)),rfl⟩
    exact ⟨Set.toFinite _, (Set.ncard_le_ncard h).trans
      ((Set.ncard_image_le (Set.toFinite U)).trans (M.rules.bound _))⟩
  exact finite_coloring j π hc hs he hi hd
    (fun x y h e => A.separated g F j x y h (congrArg Prod.snd e))
    {y | on y.1} (fun y => l y.1) hp

end Paper2.Rooted.Scheme
