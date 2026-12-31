import ExceptionalSets.Expand
import ExceptionalSets.Power

/-! §2. Lemma 3 and §3. Transfer of the residue count to the original patch. -/
open Set Filter Topology
noncomputable section
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {a : ℤ_[p]ˣ}
  {K O : Set ℤ_[p]}

/-- The pullback of the patch by the finite family of prefix isometries. -/
def pull (c : ℤ_[p]) (d : ℕ) (V : Set (iso p)) (S : Set ℤ_[p]) :=
  {x | ∃ f ∈ V, f (chart c d x) ∈ S}

theorem pull_compact (c : ℤ_[p]) (d : ℕ) {V : Set (iso p)} (fin : V.Finite)
    {S : Set ℤ_[p]} (cl : IsClosed S) : IsCompact (pull c d V S) := by
  have e : pull c d V S = ⋃ f ∈ V, (f ∘ chart c d) ⁻¹' S := by
    ext
    simp [pull]
  rw [e]
  exact (fin.isClosed_biUnion fun f _ =>
    cl.preimage (f.continuous.comp (chart_cont c d))).isCompact

theorem Returns.block (R : Returns a (K \ O)) (b : Blocks (generators a) K) :
    Blocks R.pair (pull R.c R.d (range R.V) (K ∩ O)) := by
  intro s hs w δ h x
  obtain ⟨v,act,pre⟩ := R.expand w w.len le_rfl
  have ret : v.returns (R.d+s) ((p:ℤ_[p])^R.d * δ) := by
    refine ⟨mul_ne_zero (scale_ne _ _) h.1,?_,v.extend_translation
      (c := R.c) (fun z => by rw [act,h.2.2])⟩
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,pow_add]
    apply mul_dvd_mul dvd_rfl
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,h.2.1]
  obtain ⟨y,hy,tr⟩ := b _ (by omega) v _ ret (chart R.c R.d x)
  obtain ⟨i,hi⟩ := mem_iUnion.mp tr
  obtain ⟨k,hk,j,eq⟩ := pre i (Nat.le_of_lt_succ i.prop)
  rw [eq] at hi
  obtain ⟨z,hz,rfl⟩ := lift_ball _ _ _ _ (R.metric j) hi
  have ok : R.V j (chart R.c R.d z) ∈ O := by
    by_contra bad
    exact R.safe j.1 _ (chart_mem _ _ z) j.2 (Nat.le_of_lt_succ j.2.prop) ⟨hy,bad⟩
  exact ⟨z,⟨_,mem_range_self j,hy,ok⟩,mem_iUnion.mpr ⟨⟨k,Nat.lt_succ_of_le hk⟩,hz⟩⟩

/-- Lemma 3. A pair in return coordinates and its finite prefix family.
The congruence at precision two works for every prime. -/
theorem lemma3_full (ord : ∀ n : ℕ, 0 < n → a^n ≠ 1) (comp : IsCompact K)
    (thin : IsNowhereDense K) (min : Minimal (generators a) K)
    {r : ℕ} {x : ℤ_[p]} (meet : (K ∩ ball r x).Nonempty) :
    ∃ (c : ℤ_[p]) (d : ℕ) (V : Set (iso p)) (u β : ℤ_[p]ˣ) (b : ℤ_[p]),
      V.Finite ∧ (∀ v ∈ V, Isometry v) ∧
      (∀ v ∈ V, ∃ (q : ℤ_[p]ˣ) (t : ℤ_[p]), v = affine q t) ∧ (∀ n : ℕ, 0 < n → β^n ≠ 1) ∧
      β.val ∈ ball 2 1 ∧ IsCompact (pull c d V (K ∩ ball r x)) ∧
      Blocks (normalized u β b) (pull c d V (K ∩ ball r x)) := by
  have cl : IsClosed (K \ ball r x) := comp.isClosed.inter (ball_open r x).isClosed_compl
  obtain ⟨R⟩ := return_words ord cl (thin.mono sdiff_subset) (min.2 _ _ meet)
  refine ⟨R.c,R.d,range R.V,R.u,R.β,R.b,finite_range _,?_,?_,R.order,R.near,
    pull_compact _ _ (finite_range _) (comp.isClosed.inter (ball_compact _ _).isClosed),
    R.block min.1⟩
  · rintro _ ⟨j,rfl⟩
    exact R.metric j
  · rintro _ ⟨j,rfl⟩
    obtain ⟨q,hq⟩ := (R.W j.1).linear j.2 (Nat.le_of_lt_succ j.2.prop)
    let v := R.V j
    have line (x : ℤ_[p]) : v x - v 0 = q*x := by
      have e := hq x 0
      rw [sub_zero] at e
      exact e
    have unit : IsUnit q := by
      have e := line (v.symm (1 + v 0))
      rw [Homeomorph.apply_symm_apply,add_sub_cancel_right] at e
      exact ⟨⟨q,_,e.symm,by rw [mul_comm]; exact e.symm⟩,rfl⟩
    refine ⟨unit.unit,v 0,?_⟩
    exact Homeomorph.ext fun x => sub_eq_iff_eq_add.mp (line x)

theorem lemma3 (ord : ∀ n : ℕ, 0 < n → a^n ≠ 1) (comp : IsCompact K)
    (thin : IsNowhereDense K) (min : Minimal (generators a) K)
    {r : ℕ} {x : ℤ_[p]} (meet : (K ∩ ball r x).Nonempty) :
    ∃ (c : ℤ_[p]) (d : ℕ) (V : Set (iso p)) (u β : ℤ_[p]ˣ) (b : ℤ_[p]),
      V.Finite ∧ (∀ v ∈ V, Isometry v) ∧ (∀ n : ℕ, 0 < n → β^n ≠ 1) ∧
      β.val ∈ ball 2 1 ∧ IsCompact (pull c d V (K ∩ ball r x)) ∧
      Blocks (normalized u β b) (pull c d V (K ∩ ball r x)) := by
  obtain ⟨c,d,V,u,β,b,fin,iso,_,inf,near,compact,block⟩ :=
    lemma3_full ord comp thin min meet
  exact ⟨c,d,V,u,β,b,fin,iso,inf,near,compact,block⟩

theorem pull_count (c : ℤ_[p]) (d s : ℕ) {V : Set (iso p)} (fin : V.Finite)
    (metric : ∀ v ∈ V, Isometry v) (S : Set ℤ_[p]) :
    count s (pull c d V S) ≤ Nat.card V * count (d+s) S := by
  let π := PadicInt.toZModPow (p := p) s
  let σ := PadicInt.toZModPow (p := p) (d+s)
  let I := π '' pull c d V S
  have hit (i : I) : ∃ v : V, ∃ y, v.val (chart c d y) ∈ S ∧ π y = i.val := by
    obtain ⟨y,⟨v,hv,h⟩,e⟩ := i.prop
    exact ⟨⟨v,hv⟩,y,h,e⟩
  choose f y h e using hit
  let g (i : I) : V × (σ '' S) := ⟨f i,⟨_,_,h i,rfl⟩⟩
  have inj : Function.Injective g := by
    intro i j eq
    have same : f i = f j := congrArg Prod.fst eq
    have a : σ ((f i).val (chart c d (y i))) = σ ((f j).val (chart c d (y j))) :=
      congrArg (fun z => z.2.val) eq
    rw [same] at a
    have hit' := (iso_ball (f j).val (metric _ (f j).prop) (s := d+s)
      (y := chart c d (y i)) (x := chart c d (y j))).mp a
    apply Subtype.ext
    rw [← e,← e]
    exact (chart_ball _ _ _ _ _).mp hit'
  let := fin.fintype
  have bound := Fintype.card_le_of_injective g inj
  rw [Fintype.card_prod,← Nat.card_eq_fintype_card (α := V)] at bound
  exact bound

end ExceptionalSets
