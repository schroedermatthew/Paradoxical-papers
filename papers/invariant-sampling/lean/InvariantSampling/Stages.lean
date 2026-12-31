import InvariantSampling.Fork

/-! The common right factor and the limit of the shrinking neighborhoods. -/
noncomputable section
open Filter Set Topology
namespace InvariantSampling.Fusion

variable {X : Type} [MetricSpace X] {E : Setoid X} {z : X} (A : Action E z)

theorem advance (n : ℕ) (s : Stage E z) : ∃ t, Next A n s t := by
  obtain ⟨g,gz,move,sep⟩ := chooseTurn A n s
  obtain ⟨K,k,c,stay,small,apart⟩ := shrink A n s g gz sep
  let W (a : Bits) := (turn g (a n)).trans (s.W a)
  have fin : (range W).Finite := by
    have : Finite (range s.W) := s.fin.to_subtype
    let F (d : range s.W × Bool) := (turn g d.2).trans d.1.val
    apply (finite_range F).subset
    rintro _ ⟨a,rfl⟩
    exact ⟨(⟨s.W a,⟨a,rfl⟩⟩,a n),rfl⟩
  have cont (x : X) : Continuous fun a => W a x := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have eq : ∀ᶠ b : Bits in 𝓝 a, b n = a n :=
      (continuous_apply n).continuousAt ((isOpen_discrete {a n}).mem_nhds rfl)
    apply (s.cont (turn g (a n) x)).continuousAt.congr
    filter_upwards [eq] with b hb
    change s.W b (turn g (a n) x) = s.W b (turn g (b n) x)
    rw [hb]
  have moves (a : Bits) (x : X) : E.r x (W a x) := by
    apply E.trans _ (s.moves a (turn g (a n) x))
    cases a n
    · exact E.refl x
    · exact move _
  refine ⟨⟨W,fin,cont,moves,K,k,c⟩,⟨g,fun _ _ => rfl⟩,?_,?_,?_⟩
  · rintro a _ ⟨x,hx,rfl⟩
    exact ⟨_,stay (a n) x hx,rfl⟩
  · rintro a _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact small x hx y hy ⟨_,⟨a,rfl⟩⟩ (a n)
  · rintro a b ha hb _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ i hi
    change A.T i (s.W a (turn g (a n) x)) ≠ s.W b (turn g (b n) y)
    rw [ha,hb]
    exact apart x hx y hy ⟨_,⟨a,rfl⟩⟩ ⟨_,⟨b,rfl⟩⟩ ⟨i,Nat.lt_succ_of_le hi⟩

theorem stages : ∃ s : ℕ → Stage E z, ∀ n, Next A n (s n) (s (n+1)) := by
  let start : Stage E z := ⟨fun _ => Homeomorph.refl X, finite_range_const,
    fun _ => continuous_const,fun _ _ => E.refl _,univ,univ_mem,isClosed_univ⟩
  choose step hs using advance A
  exact ⟨Nat.rec start step,fun n => hs n _⟩

variable {A} (s : ℕ → Stage E z) (hs : ∀ n, Next A n (s n) (s (n+1)))
include hs

theorem limit [CompleteSpace X] (a : Bits) :
    ∃ x, Tendsto (fun n => (s n).W a z) atTop (𝓝 x) ∧
      ∀ n, x ∈ (s n).W a '' (s n).K := by
  let u (n : ℕ) := (s n).W a z
  let C (n : ℕ) := (s n).W a '' (s n).K
  have dec : Antitone C := antitone_nat_of_succ_le fun n => (hs n).2.1 a
  have mem {i j : ℕ} (h : i ≤ j) : u j ∈ C i :=
    dec h ⟨z,mem_of_mem_nhds (s j).near,rfl⟩
  have c : CauchySeq u := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε pos
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt pos
    exact ⟨n+1,fun j hj =>
      ((hs n).2.2.1 a _ (mem hj) _ (mem le_rfl)).trans hn⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete c
  exact ⟨x,hx,fun n => ((s n).W a |>.isClosedMap _ (s n).closed).mem_of_tendsto hx
    ((eventually_ge_atTop n).mono fun _ h => mem h)⟩

end InvariantSampling.Fusion
