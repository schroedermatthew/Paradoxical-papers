import SparseErrors.Selection

/-! # §3. Independent keys give common selections outside a transferable failure set -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Priority

/-- The part of Lemma 1 needed by the priority tests. Slots at each site
are independent and a repeated site reads the same vector. Only the
initial slots specified by the site's multiplicity in R are tested. -/
def Labeling (G X : Type) [Group G] [MulAction G X] [MeasurableSpace X] :=
  ∀ (R : Finset G), 1 ∈ R → ∀ (J h : ℕ), 0 < J → 0 < h →
  ∀ (A : Set X), MeasurableSet A →
  ∀ F : (x : X) → (↥(keys R x) → Fin J) → Prop,
    (∀ u : X × ℕ → Fin J, (∀ i, Measurable fun x => (u (x,i)).val) →
      Measurable fun x => F x (fun t => u t.val)) →
    (∀ x, h * (Finset.univ.filter (F x)).card ≤ Fintype.card (↥(keys R x) → Fin J)) →
      ∃ u : X × ℕ → Fin J, (∀ i, Measurable fun x => (u (x,i)).val) ∧
        ∃ m, BorelTransfer ((R⁻¹ * R) ^ (R * R⁻¹).card)
          {x | x ∈ A ∧ F x (fun t => u t.val)} A h m

def common (I R : Finset G) (x : X) :=
  (keys R x).attach.filter (fun t => t.val ∈ keys I x)

omit [MeasurableSpace X] in
theorem common_card {I R : Finset G} (sub : I ⊆ R) (x : X) :
    (common I R x).card = I.card := by
  rw [← keys_card I x]
  apply Finset.card_bij (fun a _ => a.val)
  · exact fun a ha => (Finset.mem_filter.mp ha).2
  · exact fun _ _ _ _ e => Subtype.ext e
  · exact fun a ha => ⟨⟨a,keys_mono sub x ha⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_attach _ _,ha⟩,rfl⟩

variable {J : ℕ} [MeasurableConstSMul G X] [StandardBorelSpace X]

/-- Borel test for the existence of a unique priority minimum among all R-keys
which is also an I-key. -/
theorem measurable_win {I R : Finset G} (sub : I ⊆ R) (u : X × ℕ → Fin J)
    (mu : ∀ i, Measurable fun x => (u (x,i)).val) :
    Measurable fun x => ∃ i ∈ common I R x, wins (fun t => u t.val) i := by
  let K (g : G) (l : ℕ) (x : X) := (g • x,l)
  have test (T : Finset G) (g : G) (l : ℕ) :
      Measurable fun x : X => K g l x ∈ keys T x := by
    simp only [K,key_iff]
    exact (measurableSet_lt measurable_const (measurable_count T g)).mem
  have mg (g : G) (l : ℕ) : Measurable (K g l) :=
    (measurable_const_smul g).prodMk measurable_const
  have val (g : G) (l : ℕ) : Measurable fun x => (u (K g l x)).val :=
    (mu l).comp (measurable_const_smul g)
  have rep (T : Finset G) (x : X) (t : X × ℕ) (e : t ∈ keys T x) :
      ∃ g : ↥T, K g.val t.2 x = t := by
    obtain ⟨z,l⟩ := t
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) ((key_iff T x z l).mp e))
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hg
    exact ⟨⟨_,a⟩,Prod.ext b rfl⟩
  have e : (fun x => ∃ i ∈ common I R x, wins (fun t => u t.val) i) =
      fun x => ∃ g : ↥I, ∃ l : ℕ, K g.val l x ∈ keys I x ∧
        ∀ t : ↥R, ∀ j : ℕ, K t.val j x ∈ keys R x → K t.val j x ≠ K g.val l x →
          (u (K g.val l x)).val < (u (K t.val j x)).val := by
    funext x
    apply propext
    constructor
    · rintro ⟨i,hi,h⟩
      have mem := (Finset.mem_filter.mp hi).2
      obtain ⟨g,hg⟩ := rep I x i.val mem
      refine ⟨g,i.val.2,by rwa [hg],?_⟩
      rw [hg]
      exact fun t j h' ne => h ⟨_,h'⟩ (fun eq => ne (congrArg Subtype.val eq))
    · rintro ⟨g,l,mem,h⟩
      refine ⟨⟨_,keys_mono sub x mem⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,mem⟩,?_⟩
      intro t ne
      obtain ⟨a,ha⟩ := rep R x t.val t.prop
      have tmp := h a t.val.2
      rw [ha] at tmp
      exact tmp t.prop (fun eq => ne (Subtype.ext eq))
  rw [e]
  exact Measurable.exists fun g : ↥I => Measurable.exists fun l => (test I _ _).and
    (Measurable.forall fun t : ↥R => Measurable.forall fun j => (test R _ _).imp
      (((mg t.val j).eq (mg g.val l)).not.imp (measurableSet_lt (val _ _) (val _ _)).mem))

end Priority
end SparseErrors
