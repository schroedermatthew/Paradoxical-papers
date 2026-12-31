import Paper9.AbsorbNearest
import Paper9.AbsorbRoom

/-! §6.1. On each large class, use unused smaller classes for
the reserved labels, and use the nearest forbidden point elsewhere. -/

open Set
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] {R : X → X → Prop} (A : Exhaustion R)

structure Rule (C W : Set X) (n : ℕ) (B : Set X) (f : X → X) : Prop where
  into : MapsTo f B B
  fixed : ∀ x ∈ B, x ∈ C → f x = x
  large : ∀ x ∈ B, ∃ z ∈ B, ∀ w ∈ B, A.T n z w → f w = f x
  track : ∀ i ≤ n, ∀ x ∈ B, ∀ y ∈ B,
    A.T i x y → f x ≠ f y → f x ∈ W ∧ A.T i x (f x)

variable [CompactSpace X]

lemma assign (C : Set X) (n k : ℕ) (x : X) {N : ℕ}
    (hn : 0 < N) (bn : ∀ y, {z | A.T n y z}.Finite ∧ {z | A.T n y z}.ncard ≤ N)
    (space : (fiber (A.T k) x ∩ C).ncard * (2*N) ≤ (fiber (A.T k) x).ncard) :
    ∃ f, Rule A C C n (fiber (A.T k) x) f := by
  classical
  let B := fiber (A.T k) x
  let D := B ∩ C
  have t := (A.tower n).equiv
  have u := (A.tower k).equiv
  by_cases ne : D.Nonempty
  · obtain ⟨r,rb,rc,ri⟩ := reserve t (fin (A.tower k) x) inter_subset_left hn bn space
    let L (z) := {c : D | A.T n (r c) z}
    have hD : Nonempty D := ne.to_subtype
    let b (z : X) : D := if h : (L z).Nonempty then pick _ h else Classical.arbitrary D
    have eq (z w) (h : A.T n z w) : (b z).val = (b w).val := by
      have a : L z = L w := by
        ext c
        exact ⟨fun g => t.trans g h,fun g => t.trans g (t.symm h)⟩
      simp only [b,a]
    obtain ⟨f,fixed,miss,hit,track⟩ := nearest A D n (fun z => (b z).val) eq
    have into (z) : f z ∈ D := by
      by_cases h : (options A D z n).Nonempty
      · exact hit z h
      · rw [miss z h]
        exact (b z).property
    refine ⟨f,fun z _ => (into z).1,fun z hz hc => fixed z ⟨hz,hc⟩,?_,?_⟩
    · intro y _
      let c : D := ⟨f y,into y⟩
      obtain ⟨z,hz,rz⟩ := rb c
      refine ⟨z,hz,?_⟩
      intro w _ rzw
      have rw' := t.trans rz rzw
      have lost : ¬ (options A D w n).Nonempty := by
        rintro ⟨v,hv,g⟩
        exact rc c v hv (t.trans rw' g)
      have h : (L w).Nonempty := ⟨c,rw'⟩
      have e : b w = c := by
        unfold b
        rw [dite_eq_left h]
        exact ri _ _ (t.trans (pick_mem h) (t.symm rw'))
      rw [miss w lost,e]
    · intro i hi y _ z _ r g
      have a := track i hi y z r g
      exact ⟨a.1.2,a.2⟩
  · refine ⟨fun _ => x,fun _ _ => u.refl x,?_,fun _ _ => ⟨x,u.refl x,fun _ _ _ => rfl⟩,?_⟩
    · exact fun y hy h => (ne ⟨y,hy,h⟩).elim
    · exact fun _ _ _ _ _ _ _ e => (e rfl).elim

end Paper9.Absorb
