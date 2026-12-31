import Paper2.ValueLimit

/-! The three equal-valued clopen sheets of Theorem 6, starting from the
ambient additive embedding of the box cone. -/

namespace Paper2

open TopologicalSpace Filter Topology

structure Sheets (t d : ℕ) [NeZero d] where
  V : Type
  Q : Type
  [top : TopologicalSpace V]
  [compact : CompactSpace V]
  [metrizable : MetrizableSpace V]
  [zeroDim : ZeroDimensionalSpace V]
  [perfect : PerfectSpace V]
  [nonempty : Nonempty V]
  [monoid : AddCommMonoid Q]
  X : Set V
  Y : Set V
  Z : Set V
  μ : Set V → Q
  ι : BoxCone t d →+ Q
  inj : Function.Injective ι
  simple : SimpleCone Q
  div : DivisibleCone Q
  refines : Refines Q
  splitting : Pairing.Splitting μ
  hx : IsClopen X
  hy : IsClopen Y
  hz : IsClopen Z
  nx : X.Nonempty
  ny : Y.Nonempty
  nz : Z.Nonempty
  disjoint : Disjoint Y Z
  cover : Xᶜ = Y ∪ Z
  vx : μ X = ι (BoxCone.total t d)
  vy : μ Y = ι (BoxCone.total t d)
  vz : μ Z = ι (BoxCone.total t d)

attribute [instance] Sheets.top Sheets.compact Sheets.metrizable Sheets.zeroDim
  Sheets.perfect Sheets.nonempty Sheets.monoid

/-- Flipping a single bit arbitrarily far out produces distinct nearby points. -/
theorem perfect_binary_streams : PerfectSpace (ℕ → Bool) := by
  constructor
  intro x _
  let y (n : ℕ) := Function.update x n (!(x n))
  have hlim : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with n hn
    exact (Function.update_of_ne hn.ne _ _).symm
  apply accPt_iff_nhds.mpr
  intro U hU
  obtain ⟨n, hn⟩ := (hlim.eventually hU).exists
  refine ⟨y n, ⟨hn, Set.mem_univ _⟩, fun he => ?_⟩
  have hf := congrFun he n
  simp [y] at hf

/-- §10.4. Realize the total as u + (u + u). The two cuts prescribe both
values at each step, so no cancellation in the cone is required. -/
theorem three_sheets {Q : Type} [AddCommMonoid Q] [Countable Q] {t d : ℕ} [NeZero d]
    (ht : 2 ≤ t) (hs : SimpleCone Q) (hd : DivisibleCone Q) (hr : Refines Q)
    (hc : ∀ a b : Q, a + b = 0 → a = 0 ∧ b = 0)
    (ι : BoxCone t d →+ Q) (hi : Function.Injective ι) : Nonempty (Sheets t d) := by
  have : PerfectSpace (ℕ → Bool) := perfect_binary_streams
  have : NeZero t := ⟨by omega⟩
  let u := ι (BoxCone.total t d)
  have hu : u ≠ 0 := by
    intro he
    have hzero : BoxCone.total t d = 0 := hi (he.trans (map_zero ι).symm)
    have hv : (fun _ : Fin d => (1 : ℕ)) = 0 := BoxCone.clip_eq_zero.mp hzero
    exact one_ne_zero (congrFun hv 0)
  have htotal : u + (u + u) ≠ 0 := fun h => hu (hc _ _ h).1
  obtain ⟨μ, hμ, hsum⟩ := ValueStage.realize (ℕ → Bool) hr hd hc _ htotal
  obtain ⟨X, hx, vx, vc⟩ := hμ.split_value Set.univ isClopen_univ u (u + u) hsum.symm
  rw [Set.univ_inter] at vx
  rw [show Set.univ \ X = Xᶜ by ext; simp] at vc
  obtain ⟨D, hdD, vy, vz⟩ := hμ.split_value Xᶜ hx.compl u u vc.symm
  have hn (A : Set (ℕ → Bool)) (ha : IsClopen A) (he : μ A = u) : A.Nonempty :=
    (hμ.nonempty_iff ha).mpr (he ▸ hu)
  exact ⟨{ V := ℕ → Bool
           Q := Q
           X := X
           Y := Xᶜ ∩ D
           Z := Xᶜ \ D
           μ := μ
           ι := ι
           inj := hi
           simple := hs
           div := hd
           refines := hr
           splitting := hμ
           hx := hx
           hy := hx.compl.inter hdD
           hz := hx.compl.diff hdD
           nx := hn X hx vx
           ny := hn _ (hx.compl.inter hdD) vy
           nz := hn _ (hx.compl.diff hdD) vz
           disjoint := Set.disjoint_left.mpr fun _ hy hz => hz.2 hy.2
           cover := (Set.inter_union_sdiff _ _).symm
           vx := vx
           vy := vy
           vz := vz }⟩

end Paper2
