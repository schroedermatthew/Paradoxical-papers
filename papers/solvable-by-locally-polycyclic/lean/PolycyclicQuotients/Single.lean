import PolycyclicQuotients.Passage
import PolycyclicQuotients.Polycyclic

/-! # Charts for one subgroup

Proposition 14. Let `G` have normal subgroups `S 0 ≥ S 1 ≥ ⋯ ≥ S n = 1` such that `G/S 0` is finite
and every factor is abelian of finite rational rank. For every subgroup `K` of `G` there are charts
with any given moves whose set of subgroups contains `K`. The number of their indices depends on the
ranks only. The proof goes from `G/S i` to `G/S (i+1)` with Lemma 13. -/

noncomputable section
namespace PolycyclicQuotients
open MetabelianHyperfinite
open SolvableHyperfinite.Charts (Name Valid Kernel Span Returns)
open scoped Classical Pointwise commutatorElement

/-- A tractable normal subgroup for which the numbers in (K1) are at most `b`. -/
structure Bounded {G : Type} [Group G] (A : Subgroup G) (b : ℕ) : Prop where
  kernel : Kernel A
  size : ∀ D ≤ A, D.FG → Kernel.size A D ≤ b

section Bounds
variable {G : Type} [Group G] [Countable G]

/-- By Theorem 6 an abelian normal subgroup of rational rank at most `d` has the bound
`(d + 1) * 2 ^ d`. -/
theorem bounded_abelian {A : Subgroup G} [A.Normal] (comm : ∀ a ∈ A, ∀ b ∈ A, a*b = b*a) {d : ℕ}
    (rank : RankLE ⊥ A d) : Bounded A ((d+1)*2^d) where
  kernel := kernel_abelian comm
  size D le fg := by
    have : IsMulCommutative A := IsMulCommutative.of_comm fun u v => Subtype.ext
      (comm u.val u.property v.val v.property)
    have cD : IsMulCommutative D := IsMulCommutative.of_comm fun u v => Subtype.ext
      (comm u.val (le u.property) v.val (le v.property))
    have h := SolvableHyperfinite.Charts.Kernel.size_le (A := A) (D := D)
      fun F S hF => SolvableHyperfinite.Grid.grid le fg F S hF
    have r : abelianRank D ≤ d := rank_le D cD d fun x hx => rank x fun j => le (hx j)
    refine h.trans ?_
    exact Nat.mul_le_mul (Nat.succ_le_succ r) (Nat.pow_le_pow_right (by decide) r)

/-- The trivial subgroup needs no additional indices. -/
theorem bounded_bot {A : Subgroup G} [A.Normal] (h : A = ⊥) : Bounded A 0 where
  kernel := kernel_abelian fun a ha b hb => by
    have e {g : G} (hg : g ∈ A) : g = 1 := Subgroup.mem_bot.mp (h ▸ hg)
    rw [e ha,e hb]
  size D le _ := SolvableHyperfinite.Charts.Kernel.size_le (suffices_finite (by
    rw [show D = ⊥ from le_bot_iff.mp (h ▸ le)]
    exact Set.finite_singleton 1))

end Bounds

/-! ### One step -/

/-- From `Q` to `Δ`. The bounds for the returns are chosen after the finite set `C` of Lemma 13. -/
theorem lift_charts {Δ Q : Type} [Group Δ] [Group Q] [Countable Δ] {π : Δ →* Q}
    (sur : Function.Surjective π) {b k : ℕ} (ker : Bounded π.ker b) (K : Subgroup Δ)
    (h : Charts (⊤ : Subgroup Q) k {K.map π}) : Charts (⊤ : Subgroup Δ) (k+b) {K} := by
  intro P _
  have : Countable Q := sur.countable
  let L := ProperIntegerLength.ofCountable Δ
  obtain ⟨R,T,ch⟩ := h (P.image π) fun _ _ => Subgroup.mem_top _
  obtain ⟨C,hC⟩ := passage sur ker.kernel L ch
  -- a bound for `P` and for elements of `K` over the quotients of `C`
  have ex (p : Q × Q) : ∃ h : Δ, p.1⁻¹*p.2 ∈ K.map π → h ∈ K ∧ π h = p.1⁻¹*p.2 := by
    by_cases m : p.1⁻¹*p.2 ∈ K.map π
    · obtain ⟨h,hK,e⟩ := m
      exact ⟨h,fun _ => ⟨hK,e⟩⟩
    · exact ⟨1,fun k => (m k).elim⟩
  choose ret hret using ex
  let m := max (P.sup L.len) ((C ×ˢ C).sup fun p => L.len (ret p))
  obtain ⟨D,le,fg,_,hm⟩ := hC m
  obtain ⟨R',T',ch',-⟩ := hm (fun _ => P) fun _ g hg =>
    ⟨Span.short ((Finset.le_sup (f := L.len) hg).trans (le_max_left _ _)),
      Finset.mem_image_of_mem π hg⟩
  refine ⟨_,T',(ch'.sub ?_).join (P₀ := P) (fun _ _ => Subgroup.mem_top _) (fun _ => le_rfl) ?_⟩
  · rintro _ rfl
    refine ⟨rfl,fun v hv w hw r => ?_⟩
    obtain ⟨a,e⟩ := hret (v,w) r
    have s := Finset.le_sup (f := fun p => L.len (ret p)) (Finset.mk_mem_product hv hw)
    exact ⟨ret (v,w),a,e,s.trans (le_max_right _ _)⟩
  · rw [Fintype.sum_option]
    have := ker.size D le fg
    simp only [Option.elim_none,Option.elim_some,Finset.univ_unique,Finset.sum_singleton]
    omega

/-! ### Finite groups -/

/-- For a finite group one index is enough, by Lemma 8. -/
theorem finite_charts {G : Type} [Group G] [Finite G] (K : Subgroup G) :
    Charts (⊤ : Subgroup G) 1 {K} := by
  intro P _
  let _ := Fintype.ofFinite G
  refine ⟨Finset.univ,Finset.univ,⟨fun _ _ _ => Subgroup.mem_top _,fun _ _ _ => Subgroup.mem_top _,
    fun _ _ => Subgroup.mem_top _,Finset.mem_univ _,fun _ _ => Finset.mem_univ _,fun q _ => ?_⟩⟩
  obtain ⟨r,⟨W,hW⟩,-,hr⟩ :=
    finite_grid (⊤ : Subgroup G) (Set.toFinite _) (Name G q) (Fin q) Name.see
  refine ⟨fun _ _ => Set.univ,fun _ _ => r,fun _ _ _ _ => Finset.mem_univ _,
    ⟨fun _ => ⟨(),0,trivial⟩,W,fun _ _ => Subgroup.mem_top _,fun y z e _ _ => ⟨Iff.rfl,fun _ =>
      hW y z fun g hg => ?_⟩⟩,?_⟩
  · rw [Name.shift,Name.shift]
    exact e g hg
  · rintro K' _ z hz _ g _ _ _ _
    have e := hr z g (Subgroup.mem_top g)
    rw [Name.shift,Name.shift,Name.move] at e
    have := hz.detect (Finset.mem_univ (r (g • z)*g*(r z)⁻¹)) (r z)
      (by rw [inv_mul_cancel_right]; exact e)
    rw [inv_mul_cancel_right] at this
    rwa [mul_assoc]

/-! ### The chain -/

/-- The charts on `G/S i`. -/
theorem chain_charts {G : Type} [Group G] [Countable G] (S : ℕ → Subgroup G) [∀ i, (S i).Normal]
    (down : ∀ i, S (i+1) ≤ S i) [Finite (G ⧸ S 0)] (b : ℕ → ℕ) (n : ℕ)
    (hb : ∀ i < n, Bounded ((S i).map (QuotientGroup.mk' (S (i+1)))) (b i)) (K : Subgroup G) :
    ∀ i ≤ n, Charts (⊤ : Subgroup (G ⧸ S i)) (1+∑ l ∈ Finset.range i, b l)
      {K.map (QuotientGroup.mk' (S i))} := by
  intro i
  induction i with
  | zero => exact fun _ => finite_charts _
  | succ i ih =>
    intro hi
    let φ := QuotientGroup.mk' (S (i+1))
    let ρ : G ⧸ S (i+1) →* G ⧸ S i :=
      QuotientGroup.map (S (i+1)) (S i) (MonoidHom.id G) (down i)
    have eq : ρ.comp φ = QuotientGroup.mk' (S i) := MonoidHom.ext fun _ => rfl
    have sur : Function.Surjective ρ := by
      intro y
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (S i) y
      exact ⟨φ g,rfl⟩
    have : Countable (G ⧸ S (i+1)) := (QuotientGroup.mk'_surjective (S (i+1))).countable
    have ker : ρ.ker = (S i).map φ := by
      ext q
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (S (i+1)) q
      constructor
      · intro h
        exact ⟨g,(QuotientGroup.eq_one_iff g).mp h,rfl⟩
      · rintro ⟨a,ha,e⟩
        rw [← e]
        exact (QuotientGroup.eq_one_iff a).mpr ha
    rw [Finset.sum_range_succ,← Nat.add_assoc]
    refine lift_charts sur (by rw [ker]; exact hb i hi) _ ?_
    rw [Subgroup.map_map,eq]
    exact ih (by omega)

/-- **Proposition 14.** -/
theorem one_subgroup {G : Type} [Group G] [Countable G] (n : ℕ) (S : ℕ → Subgroup G)
    [∀ i, (S i).Normal] [Finite (G ⧸ S 0)] (bot : S n = ⊥) (down : ∀ i, S (i+1) ≤ S i) (d : ℕ → ℕ)
    (fac : ∀ i < n, (∀ a ∈ S i, ∀ b ∈ S i, ⁅a,b⁆ ∈ S (i+1)) ∧ RankLE (S (i+1)) (S i) (d i))
    (K : Subgroup G) :
    Charts (⊤ : Subgroup G) (1+∑ i ∈ Finset.range n, (d i+1)*2^d i) {K} := by
  have h := chain_charts S down (fun i => (d i+1)*2^d i) n (fun i hi => ?_) K n le_rfl
  · have := lift_charts (QuotientGroup.mk'_surjective (S n)) (b := 0)
      (bounded_bot (by rw [QuotientGroup.ker_mk',bot])) K h
    exact this
  · obtain ⟨ab,rank⟩ := fac i hi
    let p := QuotientGroup.mk' (S (i+1))
    have : Countable (G ⧸ S (i+1)) := (QuotientGroup.mk'_surjective (S (i+1))).countable
    refine bounded_abelian ?_ fun x hx => ?_
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      have := (QuotientGroup.eq_one_iff ⁅a,b⁆).mpr (ab a ha b hb)
      exact commutatorElement_eq_one_iff_mul_comm.mp ((map_commutatorElement p a b).symm.trans this)
    · choose y hy e using hx
      obtain ⟨m,ne,hm⟩ := rank y hy
      refine ⟨m,ne,Subgroup.mem_bot.mpr ?_⟩
      have := (map_powers p y m).symm.trans ((QuotientGroup.eq_one_iff _).mpr hm)
      rwa [show (fun j => p (y j) ^ m j) = fun j => x j ^ m j from funext fun j => by rw [e j]]
        at this

/-- A group of finite Hirsch length has one number for all its subgroups. -/
theorem FiniteHirsch.charts {G : Type} [Group G] [Countable G] (h : FiniteHirsch G) :
    ∃ k, 0 < k ∧ ∀ K : Subgroup G, Charts (⊤ : Subgroup G) k {K} := by
  obtain ⟨n,S,nm,d,fin,bot,down,fac⟩ := h
  exact ⟨_,by omega,one_subgroup n S bot down d fac⟩

end PolycyclicQuotients
