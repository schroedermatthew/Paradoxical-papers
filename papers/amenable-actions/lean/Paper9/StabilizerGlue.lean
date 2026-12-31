import Paper9.StabilizerFold

/-! Lemma 25 and the passage from the stratum hypotheses to
global agreement and an actual binary embedding. -/

open Filter Topology TopologicalSpace Finset
open scoped Classical
noncomputable section
namespace Paper9.Embed
variable {G X S : Type} [Group G] [TopologicalSpace X] [MulAction G X]

theorem Digits.unique (d : Digits X) {J K : X → Finset G} {x y z t : X}
    (a : d.Minimal J (fun g x => g • x) x z)
    (b : d.Minimal K (fun g x => g • x) y t)
    (e : images (J x) x = images (K y) y) : z = t := by
  have le {J K : X → Finset G} {x y z t : X}
      (a : d.Minimal J (fun g x => g • x) x z)
      (b : d.Minimal K (fun g x => g • x) y t)
      (e : images (J x) x = images (K y) y) (i : ℕ) : d.code i z ≤ d.code i t := by
    have h : t ∈ images (K y) y := mem_images.mpr b.1
    rw [← e] at h
    obtain ⟨g,hg,rfl⟩ := mem_images.mp h
    exact a.2 g hg i
  exact d.sep _ _ fun i => le_antisymm (le a b e i) (le b a e.symm i)

namespace Strata
variable [PartialOrder S] [MulAction G S] [Countable S] (p : Strata G X S)

structure Resolved (p : Strata G X S) (H : S) where
  post : S → Finset S
  s : ℕ → X → X
  cont : ∀ n, Continuous (s n)
  bounded : ∀ n, Bounded G (s n)
  agree : ∀ x y, p.label x = H → p.label y = H → Orbit G x y →
    ∀ᶠ n in atTop, s n x = s n y
  freeze : ∀ x, H < p.label x →
    ∃ z, Orbit G x z ∧ H < p.label z ∧ p.label z ∈ post (p.label x) ∧
      ∀ᶠ n in atTop, s n x = z

variable [ZeroDimensionalSpace X] [SecondCountableTopology X] [T2Space X] [ContinuousConstSMul G X]

theorem lemma25 (H : S) (q : p.Cover H) : Nonempty (p.Resolved H) := by
  obtain ⟨w⟩ := makeWindow q.toLists (p.zone H) (p.zone_open H) (p.subset_zone H)
  let d := digits X
  choose s cs sel using fun m => d.select (q.fold w m) (q.fold_lc w m)
    (fun g x => g • x) continuous_const_smul (q.fold_ne w m)
  refine ⟨⟨fun W => (q.possibles W).image (fun g => g • W),s,cs,?_,?_,?_⟩⟩
  · intro m
    refine ⟨q.R.biUnion fun r => (Window.available q.toLists m).image (· * r),fun x => ?_⟩
    obtain ⟨g,hg,e⟩ := (sel m x).1
    exact ⟨g,q.fold_sub w _ _ hg,e⟩
  · intro x y hx hy h
    exact (q.same w x y hx hy h).mono fun m e => d.unique (sel m x) (sel m y) e
  intro x hx
  obtain ⟨F,sub,he⟩ := q.frozen w x hx
  obtain ⟨j,hj⟩ := he.exists
  obtain ⟨g,hg,e⟩ := (sel j x).1
  have a : g ∈ q.possibles (p.label x) := sub (hj ▸ hg)
  refine ⟨s j x,⟨g,e⟩,?_,?_,?_⟩
  · change g • x = s j x at e
    rw [← e,p.equiv]
    exact q.fixes_possibles _ g a ▸ p.strict g hx
  · change g • x = s j x at e
    rw [← e,p.equiv]
    exact mem_image_of_mem _ a
  exact he.mono fun m hm => d.unique (sel m x) (sel j x) (by rw [hm,hj])

theorem machine (h : ∀ H, Nonempty (p.Cover H)) : Nonempty (Machine G X S) := by
  let q := fun H => Classical.choice (p.lemma25 H (Classical.choice (h H)))
  obtain ⟨t,ht⟩ := p.has_tests
  choose a ha using fun H : S => rep_spec (G := G) H
  have label : ∀ x, t.label x = p.label x := congrFun ht
  refine ⟨{
    toTests := t
    post := fun H => (q H).post
    jump := fun K W => a K • W
    root := p.root
    bottom := fun x => by rw [label]; exact p.bottom x
    c := rep (G := G)
    a := a
    start := (ha _).symm.trans (p.fixed _)
    canon := fun K => by rw [← ha K,rep_eq,ha K]
    same := fun g x => by rw [label,label,p.equiv,rep_eq]
    shift := fun K x => by rw [label,label,p.equiv]
    encloses := fun K W le => by rw [← ha K]; exact (p.strict (a K)).monotone le
    stops := ha
    ahead := fun H K => ∃ g : G, g • H < K
    trans := ?_
    irrefl := ?_
    increases := ?_
    s := fun H => (q H).s
    cont := fun H => (q H).cont
    bounded := fun H => (q H).bounded
    agree := ?_
    freeze := ?_
  }⟩
  · rintro H K J ⟨g,hg⟩ ⟨u,hu⟩
    exact ⟨u*g,by rw [mul_smul]; exact lt_trans (p.strict u hg) hu⟩
  · rintro H ⟨g,hg⟩
    have b := p.strict g⁻¹ hg
    simp only [inv_smul_smul] at b
    exact p.anti _ _ b
  · intro H K l
    exact ⟨a K,by rw [← ha]; exact p.strict _ l⟩
  · intro H x y
    rw [label,label]
    exact (q H).agree x y
  · intro H x
    simp only [label]
    exact (q H).freeze x

theorem agreement (h : ∀ H, Nonempty (p.Cover H)) : Agreement G X :=
  (Classical.choice (p.machine h)).agreement

theorem embeds [Countable G] (h : ∀ H, Nonempty (p.Cover H)) :
    EmbedsE0 (Orbit G (X := X)) := lemma21 (p.agreement h)

end Strata
end Paper9.Embed
