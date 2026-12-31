import Paper9.AbsorbStep

/-! §6.2. A nested sequence of cells yields a continuous injection.
Agreement in the tail makes the cell parametrizations agree after
projection to a fixed old tower. -/

open Set Filter Topology
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] {R : X → X → Prop} {Y : Set X}
    {A : Exhaustion R} [CompactSpace X]

lemma stages [PerfectSpace X] [TotallyDisconnectedSpace X] [Nonempty X]
    (A : Exhaustion R) (hr : MinimalAF R) (hy : IsClosed Y) (sp : Sparse R Y) :
    ∃ a : ℕ → Stage A, (∀ u, (a 0).f u = Homeomorph.refl _) ∧
      ∀ n, Refines Y n (a n) (a (n+1)) := by
  let D (n : ℕ) := {a : Stage A // n ≤ a.k}
  let init : D 0 := ⟨⟨0,univ,isClopen_univ,univ_nonempty,fun _ => Homeomorph.refl X,
    finite_range_const,fun _ z => (A.tower 0).equiv.refl z⟩,le_rfl⟩
  have step (n) (a : D n) : ∃ b : D (n+1), Refines Y n a.val b.val := by
    obtain ⟨b,h⟩ := next_stage hr hy sp n a.val a.property
    exact ⟨⟨b,h.next⟩,h⟩
  choose g hg using step
  let b (n) : D n := Nat.rec (motive := D) init g n
  exact ⟨fun n => (b n).val,fun _ => rfl,fun n => hg n (b n)⟩

variable {a : ℕ → Stage A} (s : ∀ n, Refines Y n (a n) (a (n+1)))
include s

lemma limit_exists (u : Bits) : ∃ x, ∀ n, x ∈ (a n).cell u := by
  have hc (n) : IsCompact ((a n).cell u) :=
    (a n).cl.isClosed.isCompact.image ((a n).f u).continuous
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (a n).cell u) (fun n => (s n).nest u) (fun n => (a n).ne.image _)
    (hc 0) (fun n => (hc n).isClosed)
  exact ⟨x,mem_iInter.mp hx⟩

omit [CompactSpace X]

lemma prefix_agree (start : ∀ u, (a 0).f u = Homeomorph.refl _) {u v : Bits}
    (n : ℕ) (h : ∀ j < n, u j = v j) : (a n).f u = (a n).f v := by
  induction n with
  | zero => rw [start,start]
  | succ n ih =>
    obtain ⟨d,_,e⟩ := (s n).factor
    ext z
    rw [e,e,h n (Nat.lt_succ_self _),ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

lemma suffix {u v : Bits} {j : ℕ} (h : ∀ i ≥ j, u i = v i)
    (n : ℕ) (hn : j ≤ n) (z : X) :
    A.T (a j).k ((a n).f u z) ((a n).f v z) := by
  induction hn generalizing z with
  | refl =>
    let e := (A.tower (a j).k).equiv
    exact e.trans (e.symm ((a j).move u z)) ((a j).move v z)
  | @step n hn ih =>
    obtain ⟨d,_,e⟩ := (s n).factor
    rw [e,e,h n hn]
    exact ih _

lemma continuous_path (start : ∀ u, (a 0).f u = Homeomorph.refl _) {q : Bits → X}
    (hq : ∀ u n, q u ∈ (a n).cell u) : Continuous q := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  have ev : ∀ᶠ v in 𝓝 u, ∀ i ∈ Set.Iio (n+1), v i = u i := by
    apply (Set.finite_Iio _).eventually_all.mpr
    intro i _
    exact (continuous_apply i).continuousAt ((isOpen_discrete {u i}).mem_nhds rfl)
  filter_upwards [ev] with v hv
  have e := prefix_agree s start (u := v) (v := u) (n+1) hv
  have m := hq v (n+1)
  unfold Stage.cell at m
  rw [e] at m
  exact ((s n).small u _ m _ (hq u (n+1))).trans hn

lemma path_tendsto {q : Bits → X} (hq : ∀ u n, q u ∈ (a n).cell u)
    (z : ℕ → X) (hz : ∀ n, z n ∈ (a n).U) (u : Bits) :
    Tendsto (fun n => (a n).f u (z n)) atTop (𝓝 (q u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  have nest : Antitone fun k => (a k).cell u :=
    antitone_nat_of_succ_le (fun k => (s k).nest u)
  exact ((s n).small u _ (nest hm (mem_image_of_mem _ (hz m))) _ (hq u (n+1))).trans hn

lemma path_iff {q : Bits → X} (hq : ∀ u n, q u ∈ (a n).cell u) (u v : Bits) :
    R (q u) (q v) ↔ E0 u v := by
  constructor
  · intro r
    obtain ⟨j,hj⟩ := (A.union _ _).mp r
    exact ⟨j,fun n hn => (s n).sep _ _ _ (hq u _) _ (hq v _) (A.mono hn hj)⟩
  · rintro ⟨j,hj⟩
    choose z hz using fun n => (a n).ne
    have h := (path_tendsto s hq z hz u).prodMk_nhds (path_tendsto s hq z hz v)
    exact A.sub _ ((A.tower (a j).k).closed.mem_of_tendsto h
      ((eventually_ge_atTop j).mono fun n hn => suffix s hj n hn _))

end Paper9.Absorb
