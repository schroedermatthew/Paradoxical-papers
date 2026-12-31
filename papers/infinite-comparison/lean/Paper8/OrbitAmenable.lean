import Paper8.OrbitPush
import Paper8.OrbitAverage

/-! §7.2. Choose one group lift per test, push the probabilities
to the quotient group and average over the finite fibers. -/

open Finset Paper8.Tower
namespace Paper8.Orbit

variable {G Q X Y : Type} [Group G] [Group Q] [MulAction G X] [MulAction Q Y]
    (π : G →* Q) {ρ : X → Y} {b : ℕ}

lemma reindex (he : ∀ (g : G) x, ρ (g • x) = π g • ρ x)
    (F : Y → Finset X) (mem : ∀ y x, x ∈ F y ↔ ρ x = y) (card : ∀ y, (F y).card = b)
    (u : X → Weights Q) (g : G) (y : Y) :
    avg (F (π g • y)) u = avg (F y) (fun x => u (g • x)) := by
  rw [avg,avg,card,card]
  congr 1
  symm
  refine sum_nbij' (fun x => g • x) (fun x => g⁻¹ • x) ?_ ?_
    (fun _ _ => inv_smul_smul _ _) (fun _ _ => smul_inv_smul _ _) (fun _ _ => rfl)
  · intro x hx
    rw [mem,he,(mem y x).mp hx]
  · intro x hx
    rw [mem,he,(mem _ x).mp hx,map_inv,inv_smul_smul]

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem amenable (hπ : Function.Surjective π) (hs : Function.Surjective ρ)
    (he : ∀ (g : G) x, ρ (g • x) = π g • ρ x)
    (F : Y → Finset X) (mem : ∀ y x, x ∈ F y ↔ ρ x = y) (card : ∀ y, (F y).card = b)
    (cts : ∀ u : X → Weights Q, Continuous u → Continuous (fun y => ∑ x ∈ F y, u x))
    (ha : TopologicallyAmenable G X) : TopologicallyAmenable Q Y := by
  classical
  intro L δ hδ
  choose t ht using hπ
  obtain ⟨u,hu,pos,htot,heq⟩ := ha.push π (fun q => ⟨t q,ht q⟩) (L.image t) δ hδ
  have ne (y : Y) : (F y).Nonempty := by
    obtain ⟨x,hx⟩ := hs y
    exact ⟨x,(mem _ _).mpr hx⟩
  refine ⟨fun y => avg (F y) u,?_,fun y => (prob (ne y) u pos htot).1,
    fun y => (prob (ne y) u pos htot).2,?_⟩
  · unfold avg
    simp_rw [card]
    exact (cts _ hu).const_smul ((b : ℝ)⁻¹)
  · intro q hq y
    have h := avg_defect (ne y) (fun x => u (t q • x)) u (π (t q))
      (δ := δ) (fun x _ => heq _ (mem_image_of_mem _ hq) x)
    rw [← reindex π he F mem card u (t q) y,ht] at h
    exact h

end Paper8.Orbit
