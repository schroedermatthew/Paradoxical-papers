import Paper7.VariableLists
import Paper7.OrderForest

/-!
# Paper 7, §10.2. Explicit enumeration of the variable-length lists

This checks that the local successor axioms used in the weak criterion
give a genuine Borel partition. Each initial point contributes exactly the
entries with indices 0 through the length at that initial point minus one.
-/

open Function Set
namespace Paper7.Lists.Variable
variable {X : Type} [MeasurableSpace X] {R : X → X → Prop} {k : ℕ}
  (b : Variable R k)

/-- Every valid index of a list has its indicated position and length. -/
theorem entry_data (a : X) (ha : b.pos a = 0) (i : ℕ) (hi : i < b.len a) :
    b.pos (b.next^[i] a) = i ∧ b.len (b.next^[i] a) = b.len a := by
  induction i with
  | zero => exact ⟨ha,rfl⟩
  | succ i ih =>
    obtain ⟨hp,hl⟩ := ih (by omega)
    have step : b.pos (b.next^[i] a) + 1 < b.len (b.next^[i] a) := by
      rw [hp,hl]; exact hi
    rw [iterate_succ_apply',b.rise _ step,b.same _ step,hp,hl]
    exact ⟨rfl,rfl⟩

/-- Each vertex is reached from an initial point at its recorded position. -/
theorem belongs (x : X) :
    ∃ a, b.pos a = 0 ∧ b.len a = b.len x ∧ b.next^[b.pos x] a = x := by
  suffices h : ∀ i y, b.pos y = i →
      ∃ a, b.pos a = 0 ∧ b.len a = b.len y ∧ b.next^[i] a = y from h _ _ rfl
  intro i
  induction i with
  | zero => exact fun y hy => ⟨y,hy,rfl,rfl⟩
  | succ i ih =>
    intro y hy
    obtain ⟨z,hz,rfl⟩ := b.prev y (by omega)
    rw [b.rise _ hz] at hy
    obtain ⟨a,ha,hl,he⟩ := ih z (by omega)
    exact ⟨a,ha,hl.trans (b.same z hz).symm,by rw [iterate_succ_apply',he]⟩

theorem root_unique (a c : X) (ha : b.pos a = 0) (hc : b.pos c = 0)
    (i : ℕ) (hi : i < b.len a) (hj : i < b.len c)
    (h : b.next^[i] a = b.next^[i] c) : a = c := by
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨pa,la⟩ := b.entry_data a ha i (by omega)
    obtain ⟨pc,lc⟩ := b.entry_data c hc i (by omega)
    rw [iterate_succ_apply',iterate_succ_apply'] at h
    exact ih (by omega) (by omega) (b.inj _ _ (by rw [pa,la]; exact hi)
      (by rw [pc,lc]; exact hj) h)

def addresses : Set (X × ℕ) := {p | b.pos p.1 = 0 ∧ p.2 < b.len p.1}

def entry (p : b.addresses) : X := b.next^[p.val.2] p.val.1

theorem entries : Bijective b.entry := by
  constructor
  · rintro ⟨⟨a,i⟩,ha,hi⟩ ⟨⟨c,j⟩,hc,hj⟩ e
    change b.next^[i] a = b.next^[j] c at e
    have he : i = j := (b.entry_data a ha i hi).1.symm.trans
      ((congrArg b.pos e).trans (b.entry_data c hc j hj).1)
    subst j
    exact Subtype.ext (Prod.ext (b.root_unique a c ha hc i hi hj e) rfl)
  · intro x
    obtain ⟨a,ha,hl,he⟩ := b.belongs x
    have hp : b.pos x < b.len a := by rw [hl]; exact b.small x
    exact ⟨⟨(a,b.pos x),ha,hp⟩,he⟩

theorem measurable_addresses : MeasurableSet b.addresses := by
  change MeasurableSet ({p : X × ℕ | b.pos p.1 = 0} ∩ {p | p.2 < b.len p.1})
  apply MeasurableSet.inter
  · exact (b.measurable_pos.comp measurable_fst) (MeasurableSet.singleton 0)
  · exact measurableSet_lt measurable_snd (b.measurable_len.comp measurable_fst)

theorem measurable_entry : Measurable b.entry := by
  have hj : Pairing.BorelChoice (fun p : b.addresses => p.val.2) :=
    fun i => (measurable_snd.comp measurable_subtypeVal) (MeasurableSet.singleton i)
  exact Ordering.measurable_switch hj (fun i p => b.next^[i] p.val.1)
    fun i => (b.borel.iterate i).comp (measurable_fst.comp measurable_subtypeVal)

/-- The list address of a point is itself Borel. -/
theorem partition [StandardBorelSpace X] :
    ∃ e : b.addresses ≃ᵐ X, ∀ p, e p = b.next^[p.val.2] p.val.1 := by
  let : StandardBorelSpace b.addresses := b.measurable_addresses.standardBorel
  let e := Equiv.ofBijective b.entry b.entries
  have he : Measurable e := b.measurable_entry
  have hi : Measurable e.symm := by
    apply (he.measurableEmbedding e.injective).measurable_comp_iff.mp
    rw [show e ∘ e.symm = id from funext e.apply_symm_apply]
    exact measurable_id
  exact ⟨⟨e,he,hi⟩,fun _ => rfl⟩

end Paper7.Lists.Variable
