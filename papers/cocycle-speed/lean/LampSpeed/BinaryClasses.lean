import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Section 5. Measurable least members and one-based positions of old classes
inside each new finite class, under a fixed Borel order. -/

open Set MeasureTheory
open scoped Classical
noncomputable section
namespace LampSpeed.Binary

structure Exhaustion (G X : Type) [Group G] [MeasurableSpace X] [MulAction G X] where
  H : ℕ → Setoid X
  borel : ∀ n, MeasurableSet {p : X × X | (H n).r p.1 p.2}
  finite : ∀ n x, {y | (H n).r x y}.Finite
  initial : ∀ x y, (H 0).r x y → x = y
  step : ∀ n x y, (H n).r x y → (H (n+1)).r x y
  orbit : ∀ x y, (∃ n, (H n).r x y) ↔ ∃ g : G, g • x = y
  free : ∀ (x : X) (g : G), g • x = x → g = 1

namespace Exhaustion

variable {G X : Type} [Group G] [MeasurableSpace X] [MulAction G X]
  (E : Exhaustion G X)

lemma refl (n : ℕ) (x : X) : (E.H n).r x x := (E.H n).iseqv.refl x
lemma symm {n : ℕ} {x y : X} (h : (E.H n).r x y) : (E.H n).r y x :=
  (E.H n).iseqv.symm h
lemma trans {n : ℕ} {x y z : X} (h : (E.H n).r x y) (h' : (E.H n).r y z) :
    (E.H n).r x z := (E.H n).iseqv.trans h h'

lemma same {n : ℕ} {x y : X} (h : (E.H n).r x y) (z : X) :
    (E.H n).r x z ↔ (E.H n).r y z :=
  ⟨fun e => E.trans (E.symm h) e, fun e => E.trans h e⟩

lemma related {n : ℕ} {x y : X} (h : (E.H n).r x y) : ∃ g : G, g • x = y :=
  (E.orbit x y).mp ⟨n,h⟩

lemma meas_rel (n : ℕ) {f g : X → X} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => (E.H n).r (f x) (g x) :=
  measurableSet_setOfPred.mp ((E.borel n).preimage (hf.prodMk hg))

variable [Countable G] [StandardBorelSpace X]

def key (X : Type) [MeasurableSpace X] [StandardBorelSpace X] : X → ℝ :=
  (exists_measurableEmbedding_real X).choose

lemma key_embed : MeasurableEmbedding (key X) :=
  (exists_measurableEmbedding_real X).choose_spec

def enum (G : Type) [Group G] [Countable G] : ℕ → G :=
  (exists_surjective_nat G).choose

lemma enum_surj : Function.Surjective (enum G) := (exists_surjective_nat G).choose_spec

def least (n : ℕ) (x : X) (j : ℕ) : Prop :=
  (E.H n).r x (enum G j • x) ∧
    ∀ g : G, (E.H n).r x (g • x) → key X (enum G j • x) ≤ key X (g • x)

lemma exists_least (n : ℕ) (x : X) : ∃ j, E.least n x j := by
  have hf := E.finite n x
  have hx : x ∈ hf.toFinset := hf.mem_toFinset.mpr (E.refl n x)
  obtain ⟨y,hy,hm⟩ := hf.toFinset.exists_min_image (key X) ⟨x,hx⟩
  have hr : (E.H n).r x y := hf.mem_toFinset.mp hy
  obtain ⟨g,rfl⟩ := E.related hr
  obtain ⟨j,rfl⟩ := enum_surj g
  exact ⟨j,hr,fun a ha => hm _ (hf.mem_toFinset.mpr ha)⟩

def idx (n : ℕ) (x : X) := Nat.find (E.exists_least n x)
def rep (n : ℕ) (x : X) := enum G (E.idx n x) • x

lemma mem (n : ℕ) (x : X) : (E.H n).r x (E.rep n x) := (Nat.find_spec (E.exists_least n x)).1

lemma minimal {n : ℕ} {x y : X} (h : (E.H n).r x y) :
    key X (E.rep n x) ≤ key X y := by
  obtain ⟨g,rfl⟩ := E.related h
  exact (Nat.find_spec (E.exists_least n x)).2 g h

lemma rep_eq {n : ℕ} {x y : X} (h : (E.H n).r x y) : E.rep n x = E.rep n y :=
  key_embed.injective (le_antisymm (E.minimal (E.trans h (E.mem n y)))
    (E.minimal (E.trans (E.symm h) (E.mem n x))))

section
variable [MeasurableConstSMul G X]

lemma meas_idx (n : ℕ) : Measurable (E.idx n) := by
  apply measurable_find (E.exists_least n)
  intro j
  apply Measurable.setOf
  have hk := (key_embed (X := X)).measurable
  exact (E.meas_rel n measurable_id (measurable_const_smul _)).and <| Measurable.forall fun g =>
    (E.meas_rel n measurable_id (measurable_const_smul _)).imp
      (measurableSet_setOfPred.mp (measurableSet_le (hk.comp (measurable_const_smul _))
        (hk.comp (measurable_const_smul _))))

lemma meas_rep (n : ℕ) : Measurable (E.rep n) := by
  have h : Measurable (fun x : X => (E.idx n x,x)) := (E.meas_idx n).prodMk measurable_id
  have ht : Measurable (fun p : ℕ × X => enum G p.1 • p.2) :=
    measurable_from_prod_countable_right fun j => measurable_const_smul (enum G j)
  exact ht.comp h

end

/-- Least members of the old classes preceding the class of x. -/
def before (n : ℕ) (x : X) : Set X :=
  {y | (E.H (n+1)).r x y ∧ E.rep n y = y ∧ key X y < key X (E.rep n x)}

lemma finite_before (n : ℕ) (x : X) : (E.before n x).Finite :=
  (E.finite _ x).subset fun _ h => h.1

def position (n : ℕ) (x : X) : ℤ := (E.before n x).ncard + (1 : ℤ)

lemma positive (n : ℕ) (x : X) : 1 ≤ E.position n x := by unfold position; omega

lemma equal_position {n : ℕ} {x y : X} (h : (E.H n).r x y) :
    E.position n x = E.position n y := by
  have hb : E.before n x = E.before n y := by
    ext z
    simp only [before,mem_ofPred_eq,E.same (E.step n _ _ h) z,E.rep_eq h]
  rw [position,position,hb]

lemma earlier {n : ℕ} {x y : X} (h : (E.H (n+1)).r x y)
    (e : key X (E.rep n x) < key X (E.rep n y)) :
    E.position n x < E.position n y := by
  have sub : E.before n x ⊂ E.before n y := by
    refine ⟨fun z hz => ⟨(E.same h z).mp hz.1, hz.2.1, lt_trans hz.2.2 e⟩, ?_⟩
    intro back
    have hy : E.rep n x ∈ E.before n y :=
      ⟨(E.same h _).mp (E.step n _ _ (E.mem n x)), (E.rep_eq (E.mem n x)).symm,e⟩
    exact lt_irrefl _ (back hy).2.2
  have := ncard_lt_ncard sub (E.finite_before n y)
  unfold position
  omega

lemma separate {n : ℕ} {x y : X} (h : (E.H (n+1)).r x y)
    (e : E.position n x = E.position n y) : (E.H n).r x y := by
  rcases lt_trichotomy (key X (E.rep n x)) (key X (E.rep n y)) with ht|ht|ht
  · exact False.elim ((E.earlier h ht).ne e)
  · have he := key_embed.injective ht
    exact E.trans ((he ▸ E.mem n x) : (E.H n).r x (E.rep n y)) (E.symm (E.mem n y))
  · exact False.elim ((E.earlier (E.symm h) ht).ne e.symm)

lemma count_iff (n : ℕ) (x : X) (m : ℕ) : m ≤ (E.before n x).ncard ↔
    ∃ a : Fin m → G, Function.Injective a ∧ ∀ j, a j • x ∈ E.before n x := by
  let := (E.finite_before n x).fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  constructor
  · intro h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin m) ≤ Fintype.card (E.before n x) by simpa only [Fintype.card_fin] using h)
    choose a ha using fun j => E.related (f j).property.1
    refine ⟨a,?_,fun j => (ha j).symm ▸ (f j).property⟩
    intro i j e
    apply f.injective
    exact Subtype.ext ((ha i).symm.trans ((congrArg (fun g : G => g • x) e).trans (ha j)))
  · rintro ⟨a,ha,h⟩
    let f : Fin m → E.before n x := fun j => ⟨a j • x,h j⟩
    have hfi : Function.Injective f := by
      intro i j he
      have he' : a i • x = a j • x := congrArg Subtype.val he
      apply ha
      exact inv_mul_eq_one.mp (E.free x ((a i)⁻¹ * a j) (by rw [mul_smul,← he',inv_smul_smul]))
    simpa using Fintype.card_le_of_injective f hfi

lemma meas_position [MeasurableConstSMul G X] (n : ℕ) : Measurable (E.position n) := by
  have hm : Measurable (fun x => (E.before n x).ncard) := by
    apply measurable_of_Ici
    intro m
    change MeasurableSet {x | m ≤ (E.before n x).ncard}
    simp_rw [E.count_iff]
    apply Measurable.setOf
    refine Measurable.exists fun a => measurable_const.and (Measurable.forall fun j => ?_)
    have hg : Measurable (fun x : X => a j • x) := measurable_const_smul _
    have hk := (key_embed (X := X)).measurable
    exact (E.meas_rel _ measurable_id hg).and (((E.meas_rep _).comp hg).eq hg |>.and
      (measurableSet_setOfPred.mp (measurableSet_lt (hk.comp hg) (hk.comp (E.meas_rep _)))))
  exact (measurable_of_countable (fun j : ℕ => (j : ℤ) + 1)).comp hm

end Exhaustion
end LampSpeed.Binary
