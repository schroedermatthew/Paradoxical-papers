import InvariantSampling.MenusFusion
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Section 3: invariant Borel sets and simultaneous capture

We use basic open sets and countably many dense tests directly. Approx represents
the Baire property in the finer topology. A coordinate becomes constant off a meager set
by sending a basic open set into every region using finite permutations.
-/

namespace InvariantSampling.Menus

open Filter Set

variable {k : ℕ → ℕ}

lemma common_box {c d : Box k} {z : Z k} (hc : Fits c z) (hd : Fits d z) :
    ∃ e, Fits e z ∧ Refines e c ∧ Refines e d := by
  classical
  have size := Finset.card_union_le c.req d.req
  have hs := c.small
  have ht := d.small
  let e : Box k := ⟨c.len + d.len + 1,z,c.req ∪ d.req,by omega⟩
  have lc : c.len ≤ e.len := by dsimp [e]; omega
  have ld : d.len ≤ e.len := by dsimp [e]; omega
  refine ⟨e, ⟨fun _ _ => rfl, ?_⟩, refines_of hc lc Finset.subset_union_left (fun _ _ => rfl),
    refines_of hd ld Finset.subset_union_right (fun _ _ => rfl)⟩
  intro n hn r hr
  rcases Finset.mem_union.mp hr with h|h
  · exact hc.2 n (lc.trans hn) r h
  · exact hd.2 n (ld.trans hn) r h

/-- Basic neighborhood definition of openness for the finer topology. -/
def FineOpen (U : Set (Z k)) : Prop :=
  ∀ z ∈ U, ∃ c, Fits c z ∧ ∀ y, Fits c y → y ∈ U

def Approx (A : Set (Z k)) : Prop :=
  ∃ U : Set (Z k), FineOpen U ∧ Residual (fun z => z ∈ A ↔ z ∈ U)

lemma fine_approx {U : Set (Z k)} (h : FineOpen U) : Approx U :=
  ⟨U,h,DenseTest.residual fun c => ⟨c,Refines.self c,fun _ _ => Iff.rfl⟩⟩

lemma approx_compl {A : Set (Z k)} (h : Approx A) : Approx Aᶜ := by
  obtain ⟨U,ho,hU⟩ := h
  let V : Set (Z k) := {z | ∃ c, Fits c z ∧ ∀ y, Fits c y → y ∉ U}
  have hv : FineOpen V := by
    rintro z ⟨c,hc,h⟩
    exact ⟨c,hc,fun y hy => ⟨c,hy,h⟩⟩
  have hd : DenseTest (fun z => z ∈ U ∨ z ∈ V) := by
    intro c
    by_cases ha : ∃ z ∈ U, Fits c z
    · obtain ⟨z,hz,hc⟩ := ha
      obtain ⟨b,hb,hin⟩ := ho z hz
      obtain ⟨e,_,ec,eb⟩ := common_box hc hb
      exact ⟨e,ec,fun y hy => Or.inl (hin y (eb.fits y hy))⟩
    · exact ⟨c,Refines.self _,fun y hy =>
        Or.inr ⟨c,hy,fun x hx hu => ha ⟨x,hu,hx⟩⟩⟩
  refine ⟨V,hv,(hU.and hd.residual).mono ?_⟩
  rintro z ⟨hz,hz'⟩
  constructor
  · intro ha
    exact hz'.resolve_left (fun hu => ha (hz.mpr hu))
  · rintro ⟨c,hc,hv'⟩ ha
    exact hv' z hc (hz.mp ha)

lemma approx_union {A : ℕ → Set (Z k)} (h : ∀ i, Approx (A i)) :
    Approx (⋃ i, A i) := by
  choose U ho hr using h
  refine ⟨⋃ i, U i, ?_, (residual_all hr).mono ?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨c,hc,hs⟩ := ho i z hi
    exact ⟨c,hc,fun y hy => mem_iUnion.mpr ⟨i,hs y hy⟩⟩
  · intro z hz
    simp only [mem_iUnion]
    exact exists_congr hz

@[instance_reducible] private def baireSets (k : ℕ → ℕ) : MeasurableSpace (Z k) where
  MeasurableSet' := Approx
  measurableSet_empty := fine_approx fun _ h => h.elim
  measurableSet_compl := fun _ => approx_compl
  measurableSet_iUnion := fun _ => approx_union

/-- Original product Borel sets have the Baire property for the finer topology. -/
theorem borel_approx {A : Set (Z k)} (ha : MeasurableSet A) : Approx A := by
  have h : @Measurable (Z k) (Z k) (baireSets k) MeasurableSpace.pi id := by
    refine @Measurable.of_eval (Z k) ℕ (Row k) (baireSets k) _ id ?_
    intro n s _
    apply fine_approx
    intro z hz
    refine ⟨stemBox z (n+1),fits_stemBox _ _,?_⟩
    intro y hy
    have e : y n = z n := hy.1 n (Nat.lt_succ_self n)
    change y n ∈ s
    rw [e]
    exact hz
  exact h ha

lemma residual_countable {I : Type*} [Countable I] [Nonempty I]
    {P : I → Z k → Prop} (h : ∀ i, Residual (P i)) :
    Residual (fun z => ∀ i, P i z) := by
  obtain ⟨e,he⟩ := exists_surjective_nat I
  apply (residual_all (fun n => h (e n))).mono
  intro z hz i
  obtain ⟨j,rfl⟩ := he i
  exact hz j

/-- Pointwise swaps on a finite prefix. -/
abbrev Head (k : ℕ → ℕ) (l : ℕ) := ∀ i : Fin l, Row k i.val

noncomputable def changeHead (l : ℕ) (y : Z k) (a : Head k l) (x : Z k) : Z k :=
  fun i => if h : i < l then Equiv.swap (a ⟨i,h⟩) (y i) (x i) else x i

lemma changeHead_twice (l : ℕ) (y : Z k) (a : Head k l) (x : Z k) :
    changeHead l y a (changeHead l y a x) = x := by
  funext i
  by_cases hi : i < l <;> simp [changeHead,hi]

noncomputable def changeBox (l : ℕ) (y : Z k) (a : Head k l) (c : Box k) : Box k :=
  ⟨c.len,changeHead l y a c.stem,c.req,c.small⟩

lemma change_fits {l : ℕ} {y : Z k} {a : Head k l} {c : Box k} (hl : l ≤ c.len)
    {x : Z k} (hx : Fits c x) :
    Fits (changeBox l y a c) (changeHead l y a x) := by
  constructor
  · intro i hi
    simp only [changeBox,changeHead,hx.1 i hi]
  · intro i hi m hm
    have hi' : l ≤ i := hl.trans hi
    simpa [changeHead,not_lt.mpr hi'] using hx.2 i hi m hm

lemma unchange_fits {l : ℕ} {y : Z k} {a : Head k l} {c : Box k} (hl : l ≤ c.len)
    {x : Z k} (hx : Fits (changeBox l y a c) x) : Fits c (changeHead l y a x) := by
  have hf := change_fits (y := y) (a := a) (c := changeBox l y a c) hl hx
  simpa only [changeBox,changeHead_twice] using hf

lemma residual_change {P : Z k → Prop} (h : Residual P) (l : ℕ) (y : Z k) (a : Head k l) :
    Residual (fun x => P (changeHead l y a x)) := by
  obtain ⟨D,hd,hp⟩ := h
  refine ⟨fun n x => D n (changeHead l y a x), ?_, fun _ h' => hp _ h'⟩
  intro n b
  obtain ⟨c,hc,hl⟩ := lengthen b l
  obtain ⟨d,hdc,hd'⟩ := hd n (changeBox l y a c)
  have hm : l ≤ d.len := hl.trans hdc.len
  refine ⟨changeBox l y a d, Refines.trans ?_ hc, fun x hx =>
    hd' _ (unchange_fits hm hx)⟩
  refine ⟨hdc.len,hdc.req,fun x hx => ?_⟩
  have hh := unchange_fits hl (hdc.fits _ (unchange_fits hm hx))
  rwa [changeHead_twice] at hh

/-- Arbitrarily extending a prefix permits the demands from a second box. -/
lemma joint_tail (c : Box k) :
    DenseTest (fun x : Z k =>
      ∃ l, c.len ≤ l ∧ ∀ i, l ≤ i → ∀ m ∈ c.req, (m i).val ⊆ (x i).val) := by
  classical
  intro d
  obtain ⟨z,hz⟩ := fits_exists d
  have size := Finset.card_union_le d.req c.req
  have hs := c.small
  have ht := d.small
  let e : Box k := ⟨d.len+c.len+1,z,d.req ∪ c.req,by omega⟩
  have ld : d.len ≤ e.len := by dsimp [e]; omega
  have lc : c.len ≤ e.len := by dsimp [e]; omega
  refine ⟨e, refines_of hz ld Finset.subset_union_left (fun _ _ => rfl), ?_⟩
  intro x hx
  exact ⟨e.len,lc,fun i hi m hm => hx.2 i hi m (Finset.subset_union_right hm)⟩

/-- A nonempty open representative of an invariant Borel set makes it comeager.
A countable family of finite permutations suffices: for the required prefix we
only need the swaps with the fixed prefix of y. -/
lemma residual_of_open {A U : Set (Z k)} (hU : FineOpen U) (hne : U.Nonempty)
    (h : Residual (fun z => z ∈ A ↔ z ∈ U))
    (hinv : ∀ x y, SameTail x y → (x ∈ A ↔ y ∈ A)) :
    Residual (fun z => z ∈ A) := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨c,_,hc⟩ := hU z hz
  obtain ⟨y,hy⟩ := fits_exists c
  have hall (l : ℕ) : Residual (fun x => ∀ a : Head k l,
      changeHead l y a x ∈ A ↔ changeHead l y a x ∈ U) := by
    let _ : Nonempty (Head k l) := ⟨fun i => y i.val⟩
    exact residual_countable (fun a => residual_change h l y a)
  refine ((residual_all hall).and (joint_tail c).residual).mono ?_
  rintro x ⟨hx,l,hl,ht⟩
  let a : Head k l := fun i => x i.val
  have same : SameTail x (changeHead l y a x) := by
    refine eventually_atTop.mpr ⟨l,fun i hi => ?_⟩
    simp [changeHead,not_lt.mpr hi]
  apply (hinv _ _ same).mpr
  apply (hx l a).mpr
  apply hc
  constructor
  · intro i hi
    have hlt : i < l := hi.trans_le hl
    simpa [changeHead,hlt,a] using hy.1 i hi
  · intro i hi m hm
    by_cases hlt : i < l
    · simpa [changeHead,hlt,a] using hy.2 i hi m hm
    · simpa [changeHead,hlt] using ht i (not_lt.mp hlt) m hm

/-- Section 3: an invariant Borel subset of Z is meager or comeager. -/
theorem invariant_zero_one {A : Set (Z k)} (hA : MeasurableSet A)
    (hinv : ∀ x y, SameTail x y → (x ∈ A ↔ y ∈ A)) :
    Residual (fun z => z ∈ A) ∨ Residual (fun z => z ∉ A) := by
  obtain ⟨U,hU,h⟩ := borel_approx hA
  by_cases hne : U.Nonempty
  · exact Or.inl (residual_of_open hU hne h hinv)
  · exact Or.inr (h.mono (fun z hz ha => hne ⟨z,hz.mp ha⟩))

theorem coordinate_constant {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Countable A] {f : Z k → A} (hm : Measurable f)
    (hi : ∀ x y, SameTail x y → f x = f y) :
    ∃ a, Residual (fun x => f x = a) := by
  by_contra h
  obtain ⟨z⟩ := z_nonempty k
  let _ : Nonempty A := ⟨f z⟩
  have hn (a : A) : Residual (fun x => f x ≠ a) := by
    have zeroOne := invariant_zero_one (measurableSet_eq (a := a) |>.preimage hm)
      (fun x y hxy => show f x = a ↔ f y = a by rw [hi x y hxy])
    exact zeroOne.resolve_left (fun ha => h ⟨a,ha⟩)
  obtain ⟨x,hx⟩ := (residual_countable hn).exists
  exact hx (f x) rfl

/-- One invariant menu sequence agrees on a residual set with a fixed attempt,
which a dense open test captures eventually. -/
lemma capture_attempt (M : ∀ n, Z k → Finset (Fin (width k n)))
    (hm : ∀ n, Measurable (M n)) (hi : ∀ n x y, SameTail x y → M n x = M n y)
    (hs : ∀ n x, (M n x).card ≤ k n) :
    Residual (fun x => ∀ᶠ n in atTop, M n x ⊆ (x n).val) := by
  choose f hf using fun n => coordinate_constant (hm n) (hi n)
  have hcard (n : ℕ) : (f n).card ≤ k n := by
    obtain ⟨x,hx⟩ := (hf n).exists
    rw [← hx]
    exact hs n x
  let a : Attempt k := fun n => ⟨f n,hcard n⟩
  refine ((residual_all hf).and (capture_dense a).residual).mono ?_
  rintro x ⟨hx,hcap⟩
  apply hcap.mono
  intro n hn
  rw [hx n]
  exact hn

/-- On the universal product there is one class defeating all attempts simultaneously. -/
theorem capture_all (M : ℕ → ∀ n, Z k → Finset (Fin (width k n)))
    (hm : ∀ j n, Measurable (M j n))
    (hi : ∀ j n x y, SameTail x y → M j n x = M j n y)
    (hs : ∀ j n x, (M j n x).card ≤ k n) :
    ∃ z : Z k, ∀ j y, SameTail z y → ∀ᶠ n in atTop, M j n y ⊆ (y n).val := by
  obtain ⟨z,hz⟩ := (residual_all (fun j =>
    capture_attempt (M j) (hm j) (hi j) (hs j))).exists
  refine ⟨z,fun j y hy => ?_⟩
  apply ((hz j).and hy).mono
  intro n hn
  rw [← hi j n z y hy, ← hn.2]
  exact hn.1

end InvariantSampling.Menus
