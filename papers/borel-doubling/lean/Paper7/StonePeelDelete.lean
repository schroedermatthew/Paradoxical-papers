import Paper7.StonePorts

/-! # Paper 7, §2.3. Synchronous deletion of low-degree vertices

Only a port whose other endpoint survives the preceding round is
counted. A vertex deleted in this round records its sole remaining port
if there is one. Earlier deletions retain their recorded port.
-/

noncomputable section
open Function Set Classical Filter Topology
namespace Paper7.Stone.Ports

variable {V G X : Type} [TopologicalSpace V] [Group G] [TopologicalSpace X] [MulAction G X]
  (P : Ports V) (L : P.Labels G X) (D : Finset G)

namespace Peeling

def many (a : Fin 3 → Prop) : Prop := ∃ i j, i ≠ j ∧ a i ∧ a j

def sole (a : Fin 3 → Prop) : Option (Fin 3) :=
  if h : ∃ i, a i then some h.choose else none

theorem sole_eq {a : Fin 3 → Prop} {i} (hi : a i) (one : ¬many a) : sole a = some i := by
  have h : ∃ j, a j := ⟨_,hi⟩
  rw [sole,dite_eq_left h]
  exact congrArg some (by_contra fun e => one ⟨_,_,e,h.choose_spec,hi⟩)

def neighbors (a : V → G → Prop) (x : V) (g : G) (i : Fin 3) : Prop :=
  P.link x i = true ∧ a (P.dst x i) (L.step x i * g)

def live : ℕ → V → G → Prop
  | 0, _, g => g ∈ D
  | k+1, x, g => live k x g ∧ many (neighbors P L (live k) x g)

def ban : ℕ → V → G → Option (Fin 3)
  | 0, _, _ => none
  | k+1, x, g =>
    if live P L D k x g then sole (neighbors P L (live P L D k) x g) else ban k x g

theorem decreasing (x : V) (g : G) : Antitone (fun k => live P L D k x g) :=
  antitone_nat_of_succ_le fun _ h => h.1

theorem neighbors_constant (a : V → G → Prop)
    (ha : ∀ g, IsLocallyConstant (fun x => a x g)) (g : G) :
    IsLocallyConstant (fun x => neighbors P L a x g) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h (i) : ∀ᶠ y in 𝓝 x, neighbors P L a y g i = neighbors P L a x g i := by
    filter_upwards [(P.clink i).eventually_eq x,(L.cstep i).eventually_eq x,
      ((ha (L.step x i * g)).comp_continuous (P.cdst i)).eventually_eq x] with y hl hs he
    change P.link y i = P.link x i at hl
    change L.step y i = L.step x i at hs
    change a (P.dst y i) (L.step x i * g) = a (P.dst x i) (L.step x i * g) at he
    rw [neighbors,neighbors,hl,hs,he]
  filter_upwards [eventually_all.mpr h] with y e
  exact funext e

theorem live_constant (k : ℕ) (g : G) : IsLocallyConstant (fun x => live P L D k x g) := by
  induction k generalizing g with
  | zero => exact (IsLocallyConstant.iff_eventually_eq _).mpr fun _ => .of_forall fun _ => rfl
  | succ k ih =>
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(ih g).eventually_eq x,(neighbors_constant P L _ ih g).eventually_eq x]
      with y hy he
    change live P L D k y g = live P L D k x g at hy
    change neighbors P L (live P L D k) y g = neighbors P L (live P L D k) x g at he
    rw [live,live,hy,he]

theorem ban_constant (k : ℕ) (g : G) : IsLocallyConstant (fun x => ban P L D k x g) := by
  induction k with
  | zero => exact (IsLocallyConstant.iff_eventually_eq _).mpr fun _ => .of_forall fun _ => rfl
  | succ k ih =>
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hc := live_constant P L D k
    filter_upwards [(hc g).eventually_eq x,(neighbors_constant P L _ hc g).eventually_eq x,
      ih.eventually_eq x] with y hy he hb
    change live P L D k y g = live P L D k x g at hy
    change neighbors P L (live P L D k) y g = neighbors P L (live P L D k) x g at he
    change ban P L D k y g = ban P L D k x g at hb
    simp only [ban,hy,he,hb]

theorem dying (k : ℕ) {x : V} {g : G} {i : Fin 3}
    (hx : live P L D k x g) (hy : neighbors P L (live P L D k) x g i)
    (h : ¬live P L D (k+1) x g) : ban P L D (k+1) x g = some i := by
  rw [ban,ite_eq_left hx]
  exact sole_eq hy (fun e => h ⟨hx,e⟩)

theorem covered {x y : V} {g q : G} {i j : Fin 3} (hx : g ∈ D) (hy : q ∈ D)
    (fwd : ∀ k, live P L D k y q → neighbors P L (live P L D k) x g i)
    (bwd : ∀ k, live P L D k x g → neighbors P L (live P L D k) y q j) (k : ℕ)
    (h : ¬(live P L D k x g ∧ live P L D k y q)) :
    (¬live P L D k x g ∧ ban P L D k x g = some i) ∨
    (¬live P L D k y q ∧ ban P L D k y q = some j) := by
  induction k with
  | zero => exact (h ⟨hx,hy⟩).elim
  | succ k ih =>
    by_cases both : live P L D k x g ∧ live P L D k y q
    · by_cases a : live P L D (k+1) x g
      · have b := fun e => h ⟨a,e⟩
        exact .inr ⟨b,dying P L D k both.2 (bwd k both.1) b⟩
      · exact .inl ⟨a,dying P L D k both.1 (fwd k both.2) a⟩
    · rcases ih both with ⟨a,b⟩|⟨a,b⟩
      · exact .inl ⟨fun e => a e.1,by rw [ban,ite_eq_right a,b]⟩
      · exact .inr ⟨fun e => a e.1,by rw [ban,ite_eq_right a,b]⟩

def bad (k : ℕ) (x : V) : Bool := decide (∃ g ∈ D, live P L D k x g)

theorem bad_constant (k : ℕ) : IsLocallyConstant (bad P L D k) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h : ∀ᶠ y in 𝓝 x, ∀ g ∈ D, live P L D k y g = live P L D k x g :=
    D.eventually_all.mpr fun g _ => (live_constant P L D k g).eventually_eq x
  filter_upwards [h] with y he
  unfold bad
  apply decide_eq_decide.mpr
  exact exists_congr fun g => and_congr_right fun hg => iff_of_eq (he g hg)

end Peeling
end Paper7.Stone.Ports
