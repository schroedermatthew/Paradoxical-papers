import SparseErrors.Labels

/-! # §3. Enlargement of a finite equivalence relation by common priority sites -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Priority
omit [MeasurableSpace X] in
theorem small {R I : Finset G} (sub : I ⊆ R) (rone : 1 ∈ R) {J h : ℕ}
    (ratio : 2*h*(R.card-I.card) < R.card) (big : 2*h*(R.card*R.card) ≤ J) (x : X) :
    h * (Finset.univ.filter (fun f : ↥(keys R x) → Fin J =>
      ¬ ∃ i ∈ common I R x, wins f i)).card ≤ Fintype.card (↥(keys R x) → Fin J) := by
  have nz : (keys R x).Nonempty := Finset.card_pos.mp (by
    rw [keys_card];exact Finset.card_pos.mpr ⟨_,rone⟩)
  let : Nonempty ↥(keys R x) := nz.to_subtype
  have e := failure_bound (J := J) (common I R x) h
  specialize e (by rw [Fintype.card_coe,keys_card,common_card sub];exact ratio)
    (by rw [Fintype.card_coe,keys_card];exact big)
  exact e

variable [StandardBorelSpace X] [MeasurableConstSMul G X]

def disagreement (V : Finset G) (c : X → X) :=
  {x | ∃ v ∈ V, ∃ w ∈ V, c (v • x) ≠ c (w • x)}

theorem measurable_disagreement (V : Finset G) {c : X → X} (mc : Measurable c) :
    MeasurableSet (disagreement V c) := by
    have e : disagreement V c = {x | ∃ v : ↥V, ∃ w : ↥V, c (v.val • x) ≠ c (w.val • x)} := by
      ext x
      exact ⟨fun ⟨v,hv,w,hw,g⟩ => ⟨⟨_,hv⟩,⟨_,hw⟩,g⟩,
        fun ⟨v,w,g⟩ => ⟨_,v.prop,_,w.prop,g⟩⟩
    rw [e]
    exact (Measurable.exists fun v : ↥V => Measurable.exists fun w : ↥V =>
      ((mc.comp (measurable_const_smul v.val)).eq
        (mc.comp (measurable_const_smul w.val))).not).setOf

private theorem filter_ext {α : Type} (s : Finset α) (p q : α → Prop)
    {d : DecidablePred p} {e : DecidablePred q} (h : ∀ x, p x ↔ q x) :
    @Finset.filter α p d s = @Finset.filter α q e s := by
  have hp : p = q := funext fun x => propext (h x)
  subst q
  cases Subsingleton.elim d e
  rfl

theorem solution (fixing : Labeling G X) {I R : Finset G} (within : I ⊆ R) (rone : 1 ∈ R)
    {h : ℕ} (pos : 0 < h) (ratio : 2*h*(R.card-I.card) < R.card) (A : Set X) (ma : MeasurableSet A) :
    ∃ (J : ℕ) (u : X × ℕ → Fin J), (∀ i, Measurable fun x => (u (x,i)).val) ∧
      ∃ m, BorelTransfer ((R⁻¹*R) ^ (R*R⁻¹).card)
        {x | x ∈ A ∧ ¬ ∃ i ∈ common I R x, wins (fun t => u t.val) i} A h m := by
  obtain ⟨J,jpos,jbig⟩ : ∃ J : ℕ, 0 < J ∧ 2*h*(R.card*R.card) ≤ J :=
    ⟨_,Nat.succ_pos _,Nat.le_succ _⟩
  let F := fun x : X => fun f : ↥(keys R x) → Fin J =>
    ¬ ∃ i ∈ common I R x, wins f i
  have prob := small within rone ratio jbig (X := X)
  refine ⟨J,fixing R rone J h jpos pos A ma F
    (fun u hu => (measurable_win within u hu).not) ?_⟩
  intro x
  apply le_trans _ (prob x)
  apply Nat.mul_le_mul_left
  apply le_of_eq
  exact congrArg Finset.card (filter_ext _ _ _ (fun _ => Iff.rfl))

omit [StandardBorelSpace X] [MeasurableConstSMul G X] [MeasurableSpace X] in
theorem misses {I R Q V : Finset G} (sub : ∀ a ∈ V, Q.image (fun q => q*a) ⊆ R)
    (shared : ∀ a ∈ V, I ⊆ Q.image (fun q => q*a)) {J : ℕ} (u : X × ℕ → Fin J)
    (c : X → X) (lo : ∀ y, ∃ l, (c y,l) ∈ keys Q y ∧ ∀ z ∈ keys Q y, u (c y,l) ≤ u z)
    (x : X) (h : x ∈ disagreement V c) :
    ¬ ∃ i ∈ common I R x, wins (fun t => u t.val) i := by
  obtain ⟨v,hv,w,hw,ne⟩ := h
  rintro ⟨i,hi,win⟩
  have same (a : G) (ha : a ∈ V) : c (a • x) = i.val.1 := by
    obtain ⟨l,hl,le⟩ := lo (a • x)
    have mem : i.val ∈ keys Q (a • x) := by
      rw [← translated]
      exact keys_mono (shared a ha) x (Finset.mem_filter.mp hi).2
    specialize le i.val mem
    rw [← translated] at hl
    let t : ↥(keys R x) := ⟨_,keys_mono (sub a ha) x hl⟩
    have e : t = i := by
      by_contra n
      exact (win t n).not_ge le
    exact congrArg (fun z : ↥(keys R x) => z.val.1) e
  exact ne ((same v hv).trans (same w hw).symm)

/-- Apply the labeling rule to priorities. All chosen sites agree when
the least key in the full R-list is strict and belongs to I. -/
theorem agreement (fixing : Labeling G X) (V : Finset G) (one : 1 ∈ V)
    {h : ℕ} (pos : 0 < h) (s : Shape V h) (A : Set X) (ma : MeasurableSet A) :
    let R := s.Q * V
    ∃ c : X → X, Measurable c ∧ (∀ x, ∃ t ∈ s.Q, t • x = c x) ∧
      ∃ m, BorelTransfer ((R⁻¹ * R) ^ (R * R⁻¹).card)
        (A ∩ disagreement V c) A h m := by
  intro R
  have sub (v : G) (hv : v ∈ V) : s.Q.image (fun q => q*v) ⊆ R := by
    intro t ht
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_mul.mpr ⟨_,hg,_,hv,rfl⟩
  have within := (s.shared 1 one).trans (sub 1 one)
  have rone : 1 ∈ R := Finset.mem_mul.mpr ⟨1,s.one,1,one,one_mul _⟩
  obtain ⟨J,u,mu,m,hm⟩ := solution fixing within rone pos s.ratio A ma
  obtain ⟨c,mc,hit,lo⟩ := chooseSite s.Q s.one u mu
  refine ⟨c,mc,hit,_,hm.restrict ?_ (ma.inter (measurable_disagreement V mc)) pos le_rfl⟩
  rintro x ⟨hx,ne⟩
  exact ⟨hx,misses sub s.shared u c lo x ne⟩

/-- Turn a site choice into a finite Borel coarsening of r. -/
theorem merge {D T Q L : Finset G} (r : Approximation X D)
    {h : ℕ} (pos : 0 < h) (one : 1 ∈ T) (q : 1 ∈ Q) (A : Set X) (ma : MeasurableSet A)
    {c : X → X} (mc : Measurable c) (move : ∀ x, ∃ t ∈ Q, t • x = c x)
    {m : X → X → ℝ} (t : BorelTransfer L (A ∩ disagreement (D*T) c) A h m) :
    ∃ s : Approximation X ((Q*D)⁻¹ * (Q*D)), (∀ x y, r.rel x y → s.rel x y) ∧
      ∃ n, BorelTransfer L (A ∩ errors s.rel T) A h n := by
  obtain ⟨p,mp,hp,eq⟩ := representatives r
  have reaches (x : X) : ∃ g ∈ Q*D, g • x = c (p x) := by
    obtain ⟨d,hd,e⟩ := r.moves _ _ (hp x)
    obtain ⟨w,hw,g⟩ := move (p x)
    exact ⟨_,Finset.mem_mul.mpr ⟨w,hw,d,hd,rfl⟩,by rw [mul_smul,e,g]⟩
  let s : Approximation X ((Q*D)⁻¹ * (Q*D)) := {
    rel := fun x y => c (p x) = c (p y)
    eqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
    borel := ((mc.comp (mp.comp measurable_fst)).eq (mc.comp (mp.comp measurable_snd))).setOf
    moves := by
      intro x y e
      obtain ⟨g,hg,eg⟩ := reaches x
      obtain ⟨k,hk,ek⟩ := reaches y
      exact ⟨_,Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨k,hk,rfl⟩,g,hg,rfl⟩,
        by rw [mul_smul,eg,e,← ek,inv_smul_smul]⟩
    one := by
      have a : 1 ∈ Q*D := Finset.mem_mul.mpr ⟨1,q,1,r.one,one_mul _⟩
      exact Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨1,a,rfl⟩,1,a,inv_mul_cancel _⟩
    symm := by
      intro g hg
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_mul.mp hg
      obtain ⟨w,hw,rfl⟩ := Finset.mem_inv.mp ha
      exact Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨b,hb,rfl⟩,w,hw,by simp⟩ }
  refine ⟨s,fun x y e => congrArg c (eq _ _ e),_,t.restrict ?_
    (ma.inter (s.borel.errors_measurable T)) pos le_rfl⟩
  rintro x ⟨ha,g,hg,miss⟩
  obtain ⟨v,hv,ev⟩ := r.moves _ _ (hp x)
  obtain ⟨w,hw,ew⟩ := r.moves _ _ (hp (g • x))
  exact ⟨ha,v,Finset.mem_mul.mpr ⟨_,hv,1,one,mul_one _⟩,w*g,Finset.mem_mul.mpr ⟨_,hw,_,hg,rfl⟩,
    by rw [mul_smul,ev,ew]; exact miss⟩

end Priority
end SparseErrors
