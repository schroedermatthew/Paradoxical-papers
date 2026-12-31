import Paper2.Layout
import Paper2.SignedCentral
import Paper2.SignedFamily

/-! The charges of the two ends of every additional map in §7.2. -/
noncomputable section
open Classical
namespace Paper2.Layout
open Filling CompletionColors
variable {d t : ℕ} {g : Fin t → ℕ} {V : Type} [TopologicalSpace V]

def Site.left : Site d g → Prop
  | .old => False
  | .end₀ _ => True
  | .end₁ _ => False
  | .aux a => a.left

def Site.mass (k : Index d g) : Site d g → ℚ
  | .end₀ e => Aux.mass k (.j₀ e)
  | .aux a => Aux.mass k a
  | _ => 0

def fiber (r : V → Site d g) (s : Site d g) : Set V := {x | r x = s}
def src (r : V → Site d g) (a : Map d g) : Set V := {x | a.source (r x)}
def dst (r : V → Site d g) (a : Map d g) : Set V := {x | a.target (r x)}

structure Seed (G : Graph V (Color d)) (r : V → Site d g)
    (μ : Index d g → Set V → ℚ) : Prop where
  acyclic : G.graph.IsAcyclic
  lc : IsLocallyConstant r
  stop : ∀ x a, r x = .aux a → ∀ i, x ∉ G.active i
  side : ∀ x, r x ≠ .old → (x ∈ G.left ↔ (r x).left)
  hit : ∀ s, s ≠ .old → (fiber r s).Nonempty
  fill : Fills μ
  inv : ∀ k, Invariant G.pairs (μ k)
  diff : ∀ k, μ k G.left - μ k G.leftᶜ = 1
  mass : ∀ k s, s ≠ .old → μ k (fiber r s) = Site.mass k s
  sum : ∀ k, ∑ e : Cell d g, Aux.mass k (.j₀ e) = d

theorem sides (a : Map d g) (s : Site d g) :
    (a.source s → s ≠ .old ∧ s.left) ∧ (a.target s → s ≠ .old ∧ ¬s.left) := by
  rcases s with _|_|_|(_|_|_|_|_|_) <;> cases a <;>
    simp [Map.source,Map.target,Site.left,Aux.left]

namespace Seed
variable {G : Graph V (Color d)} {r : V → Site d g} {μ : Index d g → Set V → ℚ}
  (S : Seed G r μ)
include S

theorem left (a : Map d g) : src r a ⊆ G.left :=
  fun x h => (S.side x ((sides a _).1 h).1).mpr ((sides a _).1 h).2

theorem right (a : Map d g) : dst r a ⊆ G.leftᶜ :=
  fun x h => mt (S.side x ((sides a _).2 h).1).mp ((sides a _).2 h).2

theorem endpoints (a : Map d g) : (src r a).Nonempty ∧ (dst r a).Nonempty := by
  let e : Cell d g := (⟨⟨0,by omega⟩,by exact Nat.zero_ne_add_one _⟩,⟨0,fun i => Nat.zero_le _⟩)
  have ex : ∃ x y : Site d g, a.source x ∧ a.target y := by
    cases a with
    | terminal₀ u => exact ⟨.end₀ u,.aux (.r₁ u),rfl,rfl⟩
    | terminal₁ u => exact ⟨.aux (.r₀ u),.end₁ u,rfl,rfl⟩
    | link₀ u i => exact ⟨.aux (.j₀ u),.aux (.r₁ u),rfl,rfl⟩
    | link₁ u i => exact ⟨.aux (.r₀ u),.aux (.j₁ u),rfl,rfl⟩
    | alpha u => exact ⟨.aux (.j₀ u),.aux (.j₁ u),rfl,rfl⟩
    | beta => exact ⟨.aux .p₀,.aux (.r₁ e),rfl,trivial⟩
    | gamma => exact ⟨.aux (.j₀ e),.aux .p₁,trivial,rfl⟩
    | extra i => exact ⟨.aux .p₀,.aux .p₁,rfl,rfl⟩
  obtain ⟨x,y,hx,hy⟩ := ex
  obtain ⟨u,hu⟩ := S.hit x ((sides a _).1 hx).1
  obtain ⟨v,hv⟩ := S.hit y ((sides a _).2 hy).1
  exact ⟨⟨u,show a.source (r u) from (show r u = x from hu).symm ▸ hx⟩,
    ⟨v,show a.target (r v) from (show r v = y from hv).symm ▸ hy⟩⟩

theorem value (k : Index d g) : Avoidance.ClopenValue (μ k) where
  empty := by simpa using (S.inv k).1 ∅ ∅ isClopen_empty isClopen_empty
  union A B hA hB h := by
    have e := (S.inv k).1 _ _ (hA.union hB) hA
    rw [Set.union_inter_cancel_left,Set.union_sdiff_left,h.symm.sdiff_eq_left] at e
    exact e.symm

theorem row (k : Index d g) {E : Type} [Fintype E] (f : E → Aux d g)
    (hf : Function.Injective f) :
    μ k (⋃ e, fiber r (.aux (f e))) = ∑ e, Aux.mass k (f e) := by
  rw [(S.value k).sum (fun i => fiber r (.aux (f i))) (fun e => S.lc.isClopen_fiber _) (fun i j h =>
    Set.disjoint_left.mpr fun _ hi hj => h (hf (Site.aux.inj
      ((show r _ = _ from hi).symm.trans hj))))]
  exact Finset.sum_congr rfl (fun e _ => S.mass _ _ (by simp))

theorem mass_aux (k : Index d g) (a : Aux d g) :
    μ k (fiber r (.aux a)) = Aux.mass k a :=
  S.mass k _ (by simp)

theorem fiber_union (k : Index d g) {E : Type} [Fintype E] (s : Site d g)
    (f : E → Aux d g) (hf : Function.Injective f) (hn : ∀ e, s ≠ .aux (f e)) :
    μ k (fiber r s ∪ ⋃ e, fiber r (.aux (f e))) =
      μ k (fiber r s) + ∑ e, Aux.mass k (f e) := by
  rw [(S.value k).union (fiber r s) (⋃ e, fiber r (.aux (f e))) (S.lc.isClopen_fiber _)
    (isClopen_iUnion_of_finite (fun _ => S.lc.isClopen_fiber _)) ?_,S.row k f hf]
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
  exact hn i ((show r x = s from hx).symm.trans hi)

theorem balance (a : Map d g) (k : Index d g) :
    μ k (src r a) - μ k (dst r a) = Map.weight k a := by
  cases a with
  | terminal₀ e =>
    change μ k (fiber r (.end₀ e)) - μ k (fiber r (.aux (.r₁ e))) = 0
    rw [S.mass k _ (by simp),S.mass_aux]
    exact sub_self _
  | terminal₁ e =>
    change μ k (fiber r (.aux (.r₀ e))) - μ k (fiber r (.end₁ e)) = 0
    rw [S.mass_aux,S.mass k _ (by simp)]
    exact sub_self _
  | link₀ e i =>
    change μ k (fiber r (.aux (.j₀ e))) - μ k (fiber r (.aux (.r₁ e))) = 0
    rw [S.mass_aux,S.mass_aux]
    exact sub_self _
  | link₁ e i =>
    change μ k (fiber r (.aux (.r₀ e))) - μ k (fiber r (.aux (.j₁ e))) = 0
    rw [S.mass_aux,S.mass_aux]
    exact sub_self _
  | extra i =>
    change μ k (fiber r (.aux .p₀)) - μ k (fiber r (.aux .p₁)) = 0
    rw [S.mass_aux,S.mass_aux]
    exact sub_self _
  | gamma =>
    have he : src r .gamma = ⋃ e, fiber r (.aux (.j₀ e)) := by
      ext x
      simp only [src,fiber,Set.mem_ofPred_eq,Set.mem_iUnion]
      rcases r x with _|_|_|(_|_|_|_|_|_) <;> simp [Map.source]
    change μ k _ - μ k (fiber r (.aux .p₁)) = 0
    rw [he,S.row k _ (fun _ _ h => Aux.j₀.inj h), S.sum, S.mass_aux]
    exact sub_self _
  | beta =>
    have he : dst r .beta = (⋃ e, fiber r (.aux (.r₁ e))) ∪ ⋃ e, fiber r (.aux (.j₁ e)) := by
      ext x
      simp only [dst,fiber,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_union]
      rcases r x with _|_|_|(_|_|_|_|_|_) <;> simp [Map.target]
    change μ k (fiber r (.aux .p₀)) - μ k _ = 0
    rw [he,(S.value k).union (⋃ e, fiber r (.aux (.r₁ e))) (⋃ e, fiber r (.aux (.j₁ e)))
        (isClopen_iUnion_of_finite (fun _ => S.lc.isClopen_fiber _))
        (isClopen_iUnion_of_finite (fun _ => S.lc.isClopen_fiber _)) ?_,
      S.row k _ (fun _ _ h => Aux.r₁.inj h),S.row k _ (fun _ _ h => Aux.j₁.inj h),S.mass_aux]
    · have hm := S.sum k
      simp only [Aux.mass] at hm ⊢
      simp [hm]
    · refine Set.disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      have := (show r x = .aux (.r₁ i) from hi).symm.trans hj
      cases this
  | alpha e =>
    change μ k _ - μ k (fiber r (.aux (.j₁ e))) = Aux.mass k (.j₀ e)
    rw [S.mass_aux]
    by_cases h : e.2.val = 0
    · have he : src r (.alpha e) = fiber r (.aux (.j₀ e)) ∪
          ⋃ z : Box g, fiber r (.aux (.r₀ (e.1,z))) := by
        ext x
        simp only [src,fiber,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_union]
        rcases r x with _|_|_|(⟨c,z⟩|_|_|_|_|_) <;> simp [Map.source,h]
      rw [he, S.fiber_union k _ _ (by intro a b h; simpa using h) (by simp),S.mass_aux]
      simp [Aux.mass]
    · have he : src r (.alpha e) = fiber r (.aux (.j₀ e)) := by
        ext x
        simp only [src,fiber,Set.mem_ofPred_eq]
        rcases r x with _|_|_|(_|_|_|_|_|_) <;> simp [Map.source,h]
      rw [he,S.mass_aux]
      exact sub_zero _

end Seed
end Paper2.Layout
