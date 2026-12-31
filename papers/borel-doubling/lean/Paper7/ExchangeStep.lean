import Paper7.ExchangeCost
import Paper7.ExchangeBorel

/-!
# Paper 7, §15.3. The effect of one color class

Even when the displacement fixes a point, the same formula describes a
shortening and the new destination is the old partner's destination.
-/

noncomputable section
open Set Function Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ)
open Paper7.TreeGame.Fine
open scoped Paper7.TreeGame.Fine
namespace Paper7.TreeGame.Exchange

variable {n R : ℕ}

variable {s : Plan n R} {r : Round n R} {z : X n}

theorem fires.endpoints (h : fires s r z) :
    mate s r z = r.1.g • z ∧ mate s r (r.1.g • z) = z ∧
      update s r z = r.1.c ∧ update s r (r.1.g • z) = r.1.d := by
  have l : mate s r z = r.1.g • z := by rw [mate,ite_eq_left h]
  have c : update s r z = r.1.c := by rw [update,ite_eq_left h]
  refine ⟨l,?_,c,?_⟩
  · by_cases e : r.1.g • z = z
    · rw [e,l,e]
    have hn : ¬ fires s r (r.1.g • z) := fun k =>
      (paint _).separates z e (h.1.trans k.1.symm)
    rw [mate,ite_eq_right hn,inv_smul_smul,ite_eq_left h]
  · by_cases e : r.1.g • z = z
    · rw [e,c,h.2.fixed e]
    have hn : ¬ fires s r (r.1.g • z) := fun k =>
      (paint _).separates z e (h.1.trans k.1.symm)
    rw [update,ite_eq_right hn,inv_smul_smul,ite_eq_left h]

structure Effect (s : Plan n R) (r : Round n R) (z : X n) : Prop where
  undo : mate s r (mate s r z) = z
  end_at : finish (update s r) z = finish s (mate s r z)
  weak : ∀ v, pair (update s r) (mate s r) v z ≤ pair s (mate s r) v z
  strict : fires s r z ∨ update s r z ≠ s z → ∃ q ∈ products n R,
    pair (update s r) (mate s r) (q • z) z < pair s (mate s r) (q • z) z

theorem fires.effect (h : fires s r z) : Effect s r z ∧ Effect s r (r.1.g • z) := by
  obtain ⟨a,b,c,d⟩ := h.endpoints
  have k := h.2
  constructor
  · constructor
    · rw [a,b]
    · rw [finish,finish,a,c,k.right]
      exact k.first
    · intro v
      rw [pair,pair,a,c,d,k.left,k.right]
      exact k.all_drops v
    · intro _
      simp only [pair,a,c,d,k.left,k.right]
      exact k.near
  · constructor
    · rw [b,a]
    · rw [finish,finish,b,d,k.left]
      exact k.second
    · intro v
      rw [pair,pair,b,c,d,k.left,k.right,add_comm (cost _ r.1.d.val _),
        add_comm (cost _ r.1.b.val _)]
      exact k.all_drops v
    · intro _
      obtain ⟨q,hq,lt⟩ := k.far
      refine ⟨q,hq,?_⟩
      rw [pair,pair,b,c,d,k.left,k.right,add_comm (cost _ r.1.d.val _),
        add_comm (cost _ r.1.b.val _)]
      exact lt

theorem effect (s : Plan n R) (r : Round n R) (z : X n) : Effect s r z := by
  by_cases h : fires s r z
  · exact h.effect.1
  by_cases k : fires s r (r.1.g⁻¹ • z)
  · have e := k.effect.2
    rwa [smul_inv_smul] at e
  have e : mate s r z = z := by rw [mate,ite_eq_right h,ite_eq_right k]
  have eq : update s r z = s z := by rw [update,ite_eq_right h,ite_eq_right k]
  constructor
  · rw [e,e]
  · rw [finish,finish,e,eq]
  · intro v
    rw [pair,pair,e,eq]
  · intro bad
    exact ((bad.resolve_left h) eq).elim

theorem involutive (s : Plan n R) (r : Round n R) : Involutive (mate s r) :=
  fun z => (effect s r z).undo

theorem potential_le (s : Plan n R) (r : Round n R) (z : X n) :
    potential (update s r) z ≤ potential s z :=
  Finset.sum_le_sum fun q _ => traffic_le (involutive s r) (q • z)
    (fun y => (effect s r y).weak _)

theorem decrease (h : fires s r z ∨ update s r z ≠ s z) :
    potential (update s r) z < potential s z :=
  potential_lt (involutive s r) z (fun v y => (effect s r y).weak v) ((effect s r z).strict h)

theorem injective_update (hs : Injective (finish s)) (r : Round n R) :
    Injective (finish (update s r)) := by
  intro z y e
  rw [(effect s r z).end_at,(effect s r y).end_at] at e
  exact (involutive s r).injective (hs e)

theorem range_update (s : Plan n R) (r : Round n R) : range (finish (update s r)) = range (finish s) := by
  have e : finish (update s r) = finish s ∘ mate s r :=
    funext fun z => (effect s r z).end_at
  rw [e,range_comp,(involutive s r).surjective.range_eq,image_univ]

end Paper7.TreeGame.Exchange
