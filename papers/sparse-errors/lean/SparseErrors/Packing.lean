import SparseErrors.Route
import Paper9.CutTheorems

/-! # §4.3. Borel packing from a transfer, invoking the sibling comparison proof -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


open Paper9.Cut

namespace Units
variable {L : Finset G} {C A : Set X} {m : X → X → ℝ} {k : ℕ}
variable [MeasurableEq X] [MeasurableConstSMul G X]

/-- Slots are numbered from the two finite lists at the endpoints. -/
theorem chart (t : BorelTransfer L C A (2*k) m) (one : 1 ∈ L) (zero : Fin k)
    (q : ℕ) (big : L.card < q) :
    Packs (G × Equiv.Perm (Fin k)) MeasurableSet
      (C ×ˢ (Set.univ : Set (Fin k))) (A ×ˢ {zero}) (q+1) q := by
  have pos : 0 < q := (Nat.zero_le _).trans_lt big
  let E := Ticket L q
  let : Nonempty E := ⟨(⟨1,one⟩,⟨0,by omega⟩)⟩
  obtain ⟨pick,hp⟩ := select (E := E) q
  obtain ⟨slot,hs⟩ := number (E := E) q k pos
  let out := outgoing L q m
  let inc := incoming L q m
  let route (a : Fin (q+1)) (i : Fin k) (s v : Finset E) :=
    (((pick s a).1.val,Equiv.swap i zero),slot v i (pick s a))
  let f (a : Fin (q+1)) (z : X × Fin k) :=
    route a z.2 (out z.1) (inc ((pick (out z.1) a).1.val • z.1))
  have hit (a) (x) (hx : x ∈ C) : pick (out x) a ∈ out x :=
    (hp _ (enough t.toIsTransfer q big hx)).2 a
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro a
    constructor
    · apply (Set.finite_range (fun z : Fin k × Finset E × Finset E =>
        route a z.1 z.2.1 z.2.2)).subset
      rintro _ ⟨z,rfl⟩
      exact ⟨(z.2,out z.1,inc ((pick (out z.1) a).1.val • z.1)),rfl⟩
    intro v
    apply Measurable.setOf
    apply measurable_from_prod_countable_left
    intro i
    have e : (fun x => f a (x,i) = v) =
        fun x => ∃ s w : Finset E, out x = s ∧ inc ((pick s a).1.val • x) = w ∧ route a i s w = v := by
      funext x
      apply propext
      constructor
      · exact fun h => ⟨_,_,rfl,rfl,h⟩
      rintro ⟨_,_,rfl,rfl,h⟩
      exact h
    rw [e]
    exact Measurable.exists fun s => Measurable.exists fun w =>
      (measurable_list t q (fun _ => id) (fun _ => measurable_id) s).and
      (((measurable_list t q (fun g y => g⁻¹ • y) (fun _ => measurable_const_smul _) w).comp
        (measurable_const_smul (pick s a).1.val)).and measurable_const)
  · rintro a ⟨x,i⟩ hx
    change ((pick (out x) a).1.val,Equiv.swap i zero) • (x,i) ∈ _
    exact ⟨(lands t.toIsTransfer x _ (hit a x hx.1)).1,Equiv.swap_apply_left _ _⟩
  · rintro a b ⟨x,i⟩ ⟨y,j⟩ hx hy eq same
    let u := pick (out x) a
    let v := pick (out y) b
    have loc : u.1.val • x = v.1.val • y := congrArg Prod.fst same
    have hu : u ∈ inc (u.1.val • x) := (lands t.toIsTransfer x _ (hit a x hx.1)).2
    have hv : v ∈ inc (v.1.val • y) := (lands t.toIsTransfer y _ (hit b y hy.1)).2
    change slot (inc (u.1.val • x)) i u = slot (inc (v.1.val • y)) j v at eq
    rw [loc] at hu eq
    obtain ⟨e,h⟩ := hs _ (room t.toIsTransfer q _) i j _ _ hu hv eq
    rw [h] at loc
    obtain rfl := MulAction.injective v.1.val loc
    exact ⟨(hp _ (enough t.toIsTransfer q big hx.1)).1 h,Prod.ext rfl e⟩

end Units

theorem comparison_amenable {B : ℕ → Finset G} (f : LeftFolner B) : Paper9.Amenable G := by
  intro T one ε he
  obtain ⟨j,hj⟩ := ((f.enlarged T one).eventually_lt tendsto_const_nhds
    (show (1 : ℝ) < 1 + ε by simpa)).exists
  exact ⟨B j,f.nonempty j,(div_lt_iff₀ (Nat.cast_pos.mpr
    (Finset.card_pos.mpr (f.nonempty j)))).mp hj⟩

variable [Countable G] [MeasurableConstSMul G X] [StandardBorelSpace X]

/-- [SS, Theorem A] is invoked as a theorem of the sibling Lean project.
The single target sheet is the zeroth sheet. -/
theorem corollary4 {B : ℕ → Finset G} (f : LeftFolner B)
    {C A : Set X} (mc : MeasurableSet C) (ma : MeasurableSet A) (k : ℕ) (hk : 0 < k)
    {L : Finset G} {m : X → X → ℝ} (t : BorelTransfer L C A (2*k) m) :
    Packs (G × Equiv.Perm (Fin k)) MeasurableSet
      (C ×ˢ (Set.univ : Set (Fin k))) (A ×ˢ {⟨0,hk⟩}) 1 1 := by
  have h := t.widen (Finset.subset_insert 1 L)
  exact Paper9.theoremA (X := X) (comparison_amenable f) (Fin k) _ _
    (mc.prod MeasurableSet.univ) (ma.prod (measurableSet_singleton _))
    ((insert 1 L).card+1) (Nat.succ_pos _) (Units.chart h (Finset.mem_insert_self ..)
      ⟨0,hk⟩ _ (Nat.lt_succ_self _))

/-- One hyperfinite relation works for all the sets, tests and copy counts. -/
theorem simultaneous_packing {B : ℕ → Finset G} (f : LeftFolner B)
    (A : ℕ → Set X) (h0 : A 0 = Set.univ) (ma : ∀ i, MeasurableSet (A i)) :
    ∃ F, Equivalence F ∧ BorelRel F ∧ Hyperfinite F ∧
      (∀ x y : X, F x y → y ∈ MulAction.orbit G x) ∧
      ∀ i (T : Finset G) (k : ℕ) (p : 0 < k),
        Packs (G × Equiv.Perm (Fin k)) MeasurableSet
          ((A i ∩ errors F T) ×ˢ (Set.univ : Set (Fin k))) (A i ×ˢ {⟨0,p⟩}) 1 1 := by
  obtain ⟨F,e,b,h,sub,t,_⟩ := theoremsAB f A h0 ma
  refine ⟨F,e,b,h,sub,?_⟩
  intro i T k p
  obtain ⟨L,m,w,_⟩ := t i T (2*k) (by omega)
  exact corollary4 f ((ma i).inter (b.errors_measurable _)) (ma i) k p w

end SparseErrors
