import Paper7.ExchangeMoves

/-!
# Paper 7, §15.3. A decreasing local sum

At a vertex only finitely many sources can contribute departures.
To compare their contributions in one round, enlarge this finite set
by all exchange partners and sum over the resulting involution.
-/

noncomputable section
open Set Function Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ)
open Paper7.TreeGame.Fine
open scoped Paper7.TreeGame.Fine
namespace Paper7.TreeGame.Exchange

variable {n R : ℕ}

def sources (R : ℕ) (v : X n) := (products n R).image (fun g => g⁻¹ • v)

theorem within_sources {v z : X n} {w : List (Palette n)} (len : w.length ≤ R)
    (e : run w z = v) : z ∈ sources R v :=
  Finset.mem_image.mpr ⟨_,product_mem len,by rw [← e,run,inv_smul_smul]⟩

theorem cost_support {v z : X n} {w : List (Palette n)} (len : w.length ≤ R)
    (h : 0 < cost v w z) : ∃ q ∈ products n R, q • z = v := by
  induction w with
  | nil => simp [cost] at h
  | cons c w ih =>
    rw [cost] at h
    rw [List.length_cons] at len
    split at h
    · exact ⟨_,product_mem (b := w) (by omega),‹run w z = v›⟩
    · exact ih (by omega) (by omega)

theorem Improves.all_drops {s : Plan n R} {t : Template n R} {z : X n} (h : Improves s t z)
    (v : X n) :
    cost v t.c.val z + cost v t.d.val (t.g • z) ≤
      cost v t.a.val z + cost v t.b.val (t.g • z) := by
  by_cases hv : ∃ q : Γ n, q • z = v
  · obtain ⟨q,rfl⟩ := hv
    exact h.drops q
  have left : ¬0 < cost v t.c.val z := by
    intro e
    obtain ⟨q,_,eq⟩ := cost_support t.c.property e
    exact hv ⟨q,eq⟩
  have right : ¬0 < cost v t.d.val (t.g • z) := by
    intro e
    obtain ⟨q,_,eq⟩ := cost_support t.d.property e
    exact hv ⟨q * t.g,by rw [mul_smul,eq]⟩
  omega

def traffic (s : Plan n R) (v : X n) := ∑ z ∈ sources R v, cost v (s z).val z
def potential (s : Plan n R) (z : X n) := ∑ q ∈ products n R, traffic s (q • z)

def pair (s : Plan n R) (p : X n → X n) (v z : X n) :=
  cost v (s z).val z + cost v (s (p z)).val (p z)

variable {p : X n → X n} {s u : Plan n R}

theorem paired_sum (hp : Involutive p) (s : Plan n R) (v : X n)
    (A : Finset (X n)) (sub : sources R v ⊆ A) :
    ∑ z ∈ A ∪ A.image p, pair s p v z = traffic s v + traffic s v := by
  let B := A ∪ A.image p
  have closed (z) (hz : z ∈ B) : p z ∈ B := by
    rcases Finset.mem_union.mp hz with h|h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem p h)
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      rw [hp y]
      exact Finset.mem_union_left _ hy
  have e : traffic s v = ∑ z ∈ B, cost v (s z).val z := by
    apply Finset.sum_subset (sub.trans Finset.subset_union_left)
    intro z _ hz
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨q,hq,rfl⟩ := cost_support (s z).property h
    exact hz (Finset.mem_image.mpr ⟨q,hq,inv_smul_smul q z⟩)
  unfold pair
  rw [Finset.sum_add_distrib,e]
  refine congrArg (_ + ·) ?_
  exact Finset.sum_nbij' p p closed closed (fun z _ => hp z) (fun z _ => hp z) (fun _ _ => rfl)

theorem traffic_le (hp : Involutive p) (v : X n)
    (le : ∀ z, pair u p v z ≤ pair s p v z) : traffic u v ≤ traffic s v := by
  have h := Finset.sum_le_sum (s := sources R v ∪ (sources R v).image p) (fun z _ => le z)
  rw [paired_sum hp _ _ _ (Finset.Subset.refl _),paired_sum hp _ _ _ (Finset.Subset.refl _)] at h
  omega

theorem traffic_lt (hp : Involutive p) (v z : X n)
    (le : ∀ y, pair u p v y ≤ pair s p v y) (lt : pair u p v z < pair s p v z) :
    traffic u v < traffic s v := by
  let A := insert z (sources R v)
  have sub := Finset.subset_insert z (sources R v)
  have hz : z ∈ A ∪ A.image p := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have h := Finset.sum_lt_sum (fun y _ => le y) ⟨z,hz,lt⟩
  rw [paired_sum hp _ _ _ sub,paired_sum hp _ _ _ sub] at h
  omega

theorem potential_lt (hp : Involutive p) (z : X n)
    (le : ∀ v y, pair u p v y ≤ pair s p v y)
    (lt : ∃ q ∈ products n R, pair u p (q • z) z < pair s p (q • z) z) :
    potential u z < potential s z := by
  obtain ⟨q,hq,h⟩ := lt
  exact Finset.sum_lt_sum (fun _ _ => traffic_le hp _ (le _))
    ⟨q,hq,traffic_lt hp _ _ (le _) h⟩

end Paper7.TreeGame.Exchange
