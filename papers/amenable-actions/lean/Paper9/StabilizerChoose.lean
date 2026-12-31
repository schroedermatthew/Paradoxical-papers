import Paper9.StabilizerPriority

/-! The finite decision at a state. Prefer the greatest passing
priority entry when there is one. Otherwise take the passing entry
of least enumeration number. This gives a locally constant decision
at each time and a fixed eventual decision on a real transition. -/

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace Paper9.Embed
variable {S X : Type} [PartialOrder S] [Countable S] [TopologicalSpace X]

structure Tests (S X : Type) [PartialOrder S] [TopologicalSpace X] where
  label : X → S
  test : ℕ → S → X → Prop
  lc : ∀ n K, LC (test n K)
  exact : ∀ K x, ∀ᶠ n in atTop, test n K x ↔ K ≤ label x

namespace Tests
variable (p : Tests S X)

def candidates (n : ℕ) (H : S) (x : X) : Finset S :=
  (seg n).filter fun K => H < K ∧ p.test n K x

theorem candidates_lc (n : ℕ) (H : S) : LC (p.candidates n H) := by
  intro x
  filter_upwards [(seg n).eventually_all.mpr fun K _ => p.lc n K x] with y hy
  exact filter_congr fun K hK => by rw [hy K hK]

theorem stable (H : S) (x : X) (F : Finset S) :
    ∀ᶠ n in atTop, p.candidates n H x ∩ F = F.filter (fun K => H < K ∧ K ≤ p.label x) := by
  have e : ∀ᶠ n in atTop, ∀ K ∈ F, K ∈ seg n ∧ (p.test n K x ↔ K ≤ p.label x) :=
    F.eventually_all.mpr fun K _ =>
      ((eventually_gt_atTop (idx K)).mono fun _ h => mem_seg.mpr h).and (p.exact K x)
  filter_upwards [e] with n hn
  ext K
  by_cases hk : K ∈ F
  · simp only [candidates,mem_inter,mem_filter,hk,(hn K hk).1,(hn K hk).2,true_and,and_true]
  · simp [hk]

def choose (H : S) (P C : Finset S) : S :=
  if h : ∃ K ∈ C ∩ P, ∀ L ∈ C ∩ P, L ≤ K then h.choose
  else if e : C.Nonempty then (C.exists_min_image idx e).choose
  else H

def decision (P : Finset S) (n : ℕ) (H : S) (x : X) : S :=
  choose H P (p.candidates n H x)

theorem decision_lc (P : Finset S) (n : ℕ) (H : S) : LC (p.decision P n H) :=
  (p.candidates_lc n H).map _

theorem decide_eventually (H : S) (x : X) (P : Finset S) (h : H < p.label x) :
    ∃ K : S, H < K ∧ K ≤ p.label x ∧
      (K = p.label x ∨ (p.label x ∉ P ∧ (K ∈ P ∨ idx K ≤ idx (p.label x)))) ∧
      ∀ᶠ n in atTop, p.decision P n H x = K := by
  let W := p.label x
  let F := P.filter fun K => H < K ∧ K ≤ W
  have es : ∀ᶠ n in atTop, p.candidates n H x ∩ P = F := p.stable H x P
  by_cases e : ∃ K ∈ F, ∀ L ∈ F, L ≤ K
  · let K := e.choose
    have hk : K ∈ F := e.choose_spec.1
    refine ⟨K,(mem_filter.mp hk).2.1,(mem_filter.mp hk).2.2,?_,?_⟩
    · by_cases hw : W ∈ P
      · exact Or.inl (le_antisymm (mem_filter.mp hk).2.2 (e.choose_spec.2 W
          (mem_filter.mpr ⟨hw,h,le_rfl⟩)))
      exact Or.inr ⟨hw,Or.inl (mem_filter.mp hk).1⟩
    filter_upwards [es] with n hn
    simp only [decision,choose,hn,dite_eq_left e]
    rfl
  have hw : W ∉ P := fun a => e ⟨W,mem_filter.mpr ⟨a,h,le_rfl⟩,
    fun _ hk => (mem_filter.mp hk).2.2⟩
  let T := seg (idx W + 1) (S := S)
  let D := T.filter fun K => H < K ∧ K ≤ W
  have wd : W ∈ D := mem_filter.mpr ⟨mem_seg.mpr (Nat.lt_succ_self _),h,le_rfl⟩
  obtain ⟨K,hk,kl⟩ := D.exists_min_image idx ⟨W,wd⟩
  refine ⟨K,(mem_filter.mp hk).2.1,(mem_filter.mp hk).2.2,
    Or.inr ⟨hw,Or.inr (kl W wd)⟩,?_⟩
  have et : ∀ᶠ n in atTop, p.candidates n H x ∩ T = D := p.stable H x T
  filter_upwards [es,et] with n hn hd
  have a := (mem_inter.mp (show K ∈ p.candidates n H x ∩ T by rwa [hd])).1
  have ne : (p.candidates n H x).Nonempty := ⟨K,a⟩
  simp only [decision,choose,hn,dite_eq_right e,dite_eq_left ne]
  have hs := ((p.candidates n H x).exists_min_image idx ne).choose_spec
  have b := hs.2 K a
  apply idx_inj
  refine le_antisymm b (kl _ ?_)
  rw [← hd]
  exact mem_inter.mpr ⟨hs.1,mem_seg.mpr (Nat.lt_succ_of_le (b.trans (kl W wd)))⟩

end Tests
end Paper9.Embed
