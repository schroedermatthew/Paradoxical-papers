import Paper9.OrbitGFibers
import Paper9.AFMarks

/-! Finite labels distinguish points in each tower class.
Consequently a fixed fraction of levels can be reserved by a clopen set. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.OrbitG
open Absorb Tower Embed
variable {G X : Type} [Group G] [MetricSpace X] [CompactSpace X]
  [TotallyDisconnectedSpace X] [Nonempty X] {R : X → X → Prop} {A B C : Set X}


omit [CompactSpace X] [TotallyDisconnectedSpace X] [Nonempty X] in
lemma clopen_of_lc (h : LC fun x => x ∈ A) : IsClopen A := by
  constructor
  · rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with z hz using fun u => hx (hz ▸ u)
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with z hz using hz.symm ▸ hx

theorem labels (t : AFTower R) :
    ∃ f : X → X, LC f ∧ ∀ x, InjOn f (fiber R x) := by
  choose V hv th xv _ using fun x : X => AF.small t isOpen_univ (mem_univ x)
  obtain ⟨f,hf,_,loc⟩ := choose_cover (T := Eq) V hv (by rintro i x _ rfl; rfl)
    (fun x => ⟨x,xv x⟩)
  refine ⟨f,loc,?_⟩
  intro x a ha b hb e
  exact th (f b) (e ▸ hf a) (hf b) (t.equiv.trans (t.equiv.symm ha) hb)

omit [TotallyDisconnectedSpace X] [Nonempty X] in
lemma labels_lc (t : AFTower R) {f : X → X} (loc : LC f) (c : IsClopen C) :
    LC (fun x => f '' (fiber R x ∩ C)) := by
  obtain ⟨F,hF,m,cov⟩ := charts t
  intro x
  have all : ∀ᶠ z in 𝓝 x, ∀ g ∈ F, f (g z) = f (g x) ∧ ((g z ∈ C) = (g x ∈ C)) :=
    hF.eventually_all.mpr fun g _ => g.continuous.continuousAt.eventually
      ((loc (g x)).and (lc_mem c (g x)))
  filter_upwards [all] with z hz
  ext y
  constructor
  · rintro ⟨w,⟨r,k⟩,rfl⟩
    obtain ⟨g,hg,rfl⟩ := cov z w r
    exact ⟨g x,⟨m g hg x,(hz g hg).2 ▸ k⟩,(hz g hg).1.symm⟩
  · rintro ⟨w,⟨r,k⟩,rfl⟩
    obtain ⟨g,hg,rfl⟩ := cov x w r
    exact ⟨g z,⟨m g hg z,(hz g hg).2.symm ▸ k⟩,(hz g hg).1⟩

lemma mass_lc (t : AFTower R) (c : IsClopen C) : LC fun x => (fiber R x ∩ C).ncard := by
  obtain ⟨f,loc,inj⟩ := labels t
  have e (x) := ((inj x).mono (inter_subset_left (t := C))).ncard_image
  intro x
  filter_upwards [labels_lc t loc c x] with z hz
  rw [← e z,← e x,hz]

omit [CompactSpace X] [TotallyDisconnectedSpace X] [Nonempty X] in
theorem fiber_same (t : AFTower R) {x y} (r : R x y) : fiber R x = fiber R y :=
  Set.ext fun _ => ⟨fun k => t.equiv.trans (t.equiv.symm r) k,fun k => t.equiv.trans r k⟩

theorem quota (t : AFTower R) (n : ℕ) :
    ∃ V, IsClopen V ∧ ∀ x, (fiber R x ∩ V).ncard = (fiber R x).ncard / n := by
  obtain ⟨f,loc,inj⟩ := labels t
  choose L sub card using fun S : Set X => Set.exists_subset_card_eq (s := S)
    (Nat.div_le_self _ n)
  let V := {z | f z ∈ L (f '' fiber R z)}
  have all : LC fun x => f '' fiber R x := by
    simpa only [inter_univ] using labels_lc t loc isClopen_univ
  refine ⟨V,clopen_of_lc ?_,?_⟩
  · intro x
    filter_upwards [loc x,all x] with z hz h
    simp only [V,mem_ofPred_eq,hz,h]
  · intro x
    have eq : f '' (fiber R x ∩ V) = L (f '' fiber R x) := by
      ext y
      constructor
      · rintro ⟨z,⟨r,hz⟩,rfl⟩
        rw [fiber_same t (show R x z from r)]
        exact hz
      · intro h
        obtain ⟨z,hz,rfl⟩ := sub _ h
        refine ⟨z,⟨hz,?_⟩,rfl⟩
        change f z ∈ L (f '' fiber R z)
        rwa [← fiber_same t (show R x z from hz)]
    rw [← ((inj x).mono (inter_subset_left (t := V))).ncard_image,eq,card,(inj x).ncard_image]

end Paper9.OrbitG
