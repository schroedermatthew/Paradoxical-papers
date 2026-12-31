import Paper11.SourceRule

/-!
# Paper 11: the three zones (Sections 8.5 and 13.2)

The first zone contains the old trees with finite marks, the copies of their terminals and the points of `S` over the cycles. The second zone contains the old trees
with infinite marks, the copies of their terminals and the points of `S` over the two lines. The third zone contains the points of `S` over the last point and the
layers. Each zone is a countable union of closed sets, the loads of Section 8.5 are locally constant on each zone, and the edges with positive load stay in a zone.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology Filter

/-! ### Countable unions of closed sets -/

theorem isFSigma_empty {V : Type*} [TopologicalSpace V] : IsFSigma (∅ : Set V) := IsFSigma.of_isClosed isClosed_empty
theorem isFSigma_univ {V : Type*} [TopologicalSpace V] : IsFSigma (univ : Set V) := IsFSigma.of_isClosed isClosed_univ

theorem isFSigma_preimage {V W : Type*} [TopologicalSpace V] [TopologicalSpace W] {s : Set W} (h : IsFSigma s) {f : V → W} (hf : Continuous f) :
    IsFSigma (f ⁻¹' s) := by
  obtain ⟨E, hE, rfl⟩ := h
  exact ⟨fun n => f ⁻¹' E n, fun n => (hE n).preimage hf, preimage_iUnion⟩

theorem isFSigma_sigma {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)] {s : Set (Σ i, A i)} (h : ∀ i, IsFSigma (Sigma.mk i ⁻¹' s)) : IsFSigma s := by
  choose E hE hs using h
  refine ⟨fun n => {y | y.2 ∈ E y.1 n}, fun n => isClosed_sigma_iff.2 fun i => hE i n, ?_⟩
  ext ⟨i, x⟩
  have h1 := Set.ext_iff.1 (hs i) x
  rw [mem_iUnion] at h1 ⊢
  exact h1

namespace Frame

variable {p : Par} (S : Frame p)

open Classical in
/-- The zone of a marked tree: `0` for finite marks and `1` for infinite marks. -/
noncomputable def markZone {i : Bool} (q : (p.kind i).H) : Fin 3 := if q ∈ Kind.zset then 1 else 0

theorem markZone_zero {i : Bool} {q : (p.kind i).H} : markZone q = 0 ↔ q ∉ Kind.zset := by
  rw [markZone]; split_ifs with h <;> simp [h]

theorem markZone_one {i : Bool} {q : (p.kind i).H} : markZone q = 1 ↔ q ∈ Kind.zset := by
  rw [markZone]; split_ifs with h <;> simp [h]

theorem markZone_ne_two {i : Bool} (q : (p.kind i).H) : markZone q ≠ 2 := by
  rw [markZone]; split_ifs <;> decide

theorem fsigma_markZone (i : Bool) (a : Fin 3) : IsFSigma {q : (p.kind i).H | markZone q = a} := by
  have h1 : SecondCountableTopology (p.kind i).H := Kind.instCountableH
  have h0 : TopologicalSpace.IsTopologicalBasis {U : Set (p.kind i).H | IsClopen U} := isTopologicalBasis_isClopen
  match a with
  | 0 => simp only [markZone_zero]; exact IsFSigma.of_isOpen h0 Kind.isClosed_zset.isOpen_compl
  | 1 => simp only [markZone_one]; exact IsFSigma.of_isClosed Kind.isClosed_zset
  | 2 => simp only [markZone_ne_two]; exact isFSigma_empty

/-- The zone of a vertex. -/
noncomputable def zoneOf : S.Y → Fin 3
  | ⟨.old _, q⟩ => markZone q.1
  | ⟨.xx _ _, z⟩ => markZone z.1.1
  | ⟨.ss _, u⟩ => D.part u.1.1
  | ⟨.kk _, _⟩ => 2

/-- The zones as parts of the vertex space. -/
def zone (a : Fin 3) : Zone S where
  old _ := {q | markZone q.1 = a}
  ss := {u | D.part u.1.1 = a}
  kk := {_q | (2 : Fin 3) = a}
  step u := by change D.part (D.adv 1 u.1.1) = a ↔ _; rw [D.part_adv]; rfl

theorem zone_set (a : Fin 3) : (S.zone a).set = S.zoneOf ⁻¹' {a} := by
  ext y
  rcases S.cases_Y y with ⟨i, q, rfl⟩ | ⟨i, s, q, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, q, rfl⟩ <;> exact Iff.rfl

/-- **Each zone is a countable union of closed sets.** -/
theorem fsigma_zone (a : Fin 3) : IsFSigma (S.zoneOf ⁻¹' {a}) := isFSigma_sigma fun
  | .old i => isFSigma_preimage (fsigma_markZone i a) continuous_fst
  | .xx i _ => isFSigma_preimage (fsigma_markZone i a) (continuous_subtypeVal.comp continuous_fst)
  | .ss _ => isFSigma_preimage (D.fsigma_part a) (continuous_fst.comp continuous_fst)
  | .kk _ => by
    by_cases h : (2 : Fin 3) = a
    · exact (congrArg IsFSigma (eq_univ_of_forall fun _ => h)).mpr isFSigma_univ
    · exact (congrArg IsFSigma (eq_empty_of_forall_notMem fun _ h' => h h')).mpr isFSigma_empty

variable {S} (F : Flow p)

/-- The load of an old edge is locally constant on each zone. -/
theorem edge_relLC (i : Bool) (c : Fin (p.d + 1)) (a : Fin 3) : RelLC {q : (p.kind i).H | markZone q = a} (F.edge i c) := by
  match a with
  | 0 =>
    simp only [markZone_zero]
    exact (Kind.resid_mark_relLC (K := p.kind i) F.res F.k (some (c : (p.kind i).Col))).congr fun q hq => ite_eq_right hq
  | 1 =>
    simp only [markZone_one]
    exact (RelLC.of_lc ((F.co_lc i c).comp_continuous Kind.continuous_forget)).congr fun q hq => ite_eq_left hq
  | 2 => simp only [markZone_ne_two]; exact fun q hq => hq.elim

/-- The demand is locally constant on each zone. -/
theorem demand_relLC (i : Bool) (a : Fin 3) : RelLC {q : (p.kind i).H | markZone q = a} (F.demand i) := by
  match a with
  | 0 =>
    simp only [markZone_zero]
    exact (Kind.resid_mark_relLC F.res F.k none).congr fun q hq => ite_eq_right hq
  | 1 =>
    simp only [markZone_one]
    exact (RelLC.of_lc ((F.de_lc i).comp_continuous Kind.continuous_forget)).congr fun q hq => ite_eq_left hq
  | 2 => simp only [markZone_ne_two]; exact fun q hq => hq.elim

theorem passing_lc (S : Frame p) (v : D) : IsLocallyConstant fun z : p.Qu false × S.B.P => S.passing F ((v, z.1), z.2) := by
  rcases v with ⟨n, j⟩ | ⟨e, j⟩ | _
  · exact IsLocallyConstant.const _
  · refine (F.de_lc e).comp_continuous (f := fun z : p.Qu false × S.B.P => (S.gInf e (z.1, (S.B.Λ ^ (-j)) z.2)).1.1) ?_
    exact continuous_subtypeVal.comp (continuous_fst.comp ((S.gInf e).continuous.comp (continuous_fst.prodMk ((S.B.Λ ^ (-j)).continuous.comp continuous_snd))))
  · exact IsLocallyConstant.const _

/-- **The loads are locally constant on each zone.** -/
theorem flow_isReg (J : S.Join) {κ : Fin (S.L + 1) × S.B.P → ℕ} (hκ : IsLocallyConstant κ) (a : Fin 3) : (flowRecipe F J κ).IsReg (S.zone a) where
  old i c := (edge_relLC F i c a).comp_continuous continuous_fst fun _ hq => hq
  dem i := (demand_relLC F i a).comp_continuous continuous_fst fun _ hq => hq
  mid i := ((demand_relLC F i a).comp fun v => F.k - v).comp_continuous continuous_fst fun _ hq => hq
  fan i := (demand_relLC F i a).comp_continuous continuous_fst fun _ hq => hq
  al _ := RelLC.const 0
  out _ := SSpace.relLC a fun v _ => passing_lc F S v
  stay := by
    classical
    exact SSpace.relLC a fun v _ => (passing_lc F S v).comp fun e => F.k - if D.StayOn v then e else 0
  go := by
    classical
    exact SSpace.relLC a fun v _ => (passing_lc F S v).comp fun e => if D.GoOn v then e else 0
  kid := RelLC.of_lc hκ

/-- The names of the edges that can carry a load. -/
def Used : NN p → Prop
  | .inl _ => True
  | .inr _ => False

theorem flow_used (J : S.Join) (κ : Fin (S.L + 1) × S.B.P → ℕ) {n : NN p} {y : S.Y} (h : (flowRecipe F J κ).load n y ≠ 0) : Used n := by
  rcases n with n | n
  · trivial
  · refine absurd ?_ h
    rcases n with ⟨i, j⟩ | j | j | i | i | _
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rcases S.cases_Y y with ⟨i, q, rfl⟩ | ⟨i, s, q, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, q, rfl⟩
      · rfl
      · exact ite_self _
      · rfl
      · rfl

theorem zoneOf_two (J : S.Join) (e : Bool) {u : SSpace S.B (p.Qu false)} {z : p.Th e × S.B.P} (hu : u ∈ SSpace.over S.B (p.Qu false) (SSpace.sec e))
    (h : J.two.map e (S.ss (!e) u) = S.xx e e z) : D.part u.1.1 = markZone z.1.1 := by
  rcases two_cases J e hu h with ⟨h1, h2⟩ | ⟨n, h1, h2⟩
  · rw [h1, h2, markZone_one.2 (Kind.inf_mem _)]; rfl
  · rw [h1, markZone_zero.2 (notMem_zset_of_mark h2)]; rfl

/-- **The edges that can carry a load stay in a zone.** -/
theorem zoneOf_t (J : S.Join) : ∀ {n : NN p}, Used n → ∀ y ∈ J.sys.act n, S.zoneOf (J.sys.t n y) = S.zoneOf y
  | .inl (.inl n), _, y, hy => by
    change S.zoneOf (S.one.t n y) = S.zoneOf y
    have hy' : y ∈ S.one.act n := hy
    rcases S.cases_Y y with ⟨i, q, rfl⟩ | ⟨i, s, q, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, w, rfl⟩
    · rcases S.act_old.1 hy' with ⟨c, rfl, -⟩ | ⟨rfl, h⟩
      · rw [show q = (q.1, q.2) from rfl, one_old]
        change markZone (Kind.turnFun c q.1) = markZone q.1
        have h1 : Kind.turnFun c q.1 ∈ Kind.zset ↔ q.1 ∈ Kind.zset := Kind.turnFun_mem_zset
        by_cases h : q.1 ∈ Kind.zset
        · rw [markZone_one.2 h, markZone_one.2 (h1.2 h)]
        · rw [markZone_zero.2 h, markZone_zero.2 fun h' => h (h1.1 h')]
      · rw [show S.old i q = S.old i ((⟨q.1, h⟩ : p.Th i).1, q.2) from rfl, one_term]; rfl
    · rcases S.act_xx.1 hy' with ⟨rfl, rfl⟩ | rfl
      · rw [show q = (q.1, q.2) from rfl, one_term']; rfl
      · by_cases h : s = i
        · subst h; rw [one_rj']; rfl
        · obtain rfl : s = !i := Bool.eq_not.2 h
          rw [one_rj]; rfl
    · obtain ⟨b, rfl⟩ := S.act_ss.1 hy'
      cases s
      · rw [one_ss]
        cases b
        · rfl
        · exact D.part_adv 1 u.1.1
      · rw [one_ss']
        cases b
        · rfl
        · exact D.part_adv (-1) u.1.1
    · obtain ⟨b, rfl⟩ := S.act_kk.1 hy'
      cases s
      · rw [one_kk]; rfl
      · rw [one_kk']; rfl
  | .inl (.inr e), _, y, hy => by
    change S.zoneOf (J.two.map e y) = S.zoneOf y
    rcases hy with hy | hy
    · obtain ⟨u, hu, rfl⟩ := hy
      have h1 := (J.two.swap e).left (S.ss (!e) u) ⟨u, hu, rfl⟩
      rw [fJ_whole] at h1
      obtain ⟨z, hz⟩ := h1
      have h2 : J.two.map e (S.ss (!e) u) = S.xx e e z := hz.symm
      have h3 : S.zoneOf (J.two.map e (S.ss (!e) u)) = S.zoneOf (S.ss (!e) u) := by rw [h2]; exact (zoneOf_two J e hu h2).symm
      exact h3
    · rw [fJ_whole] at hy
      obtain ⟨z, rfl⟩ := hy
      obtain ⟨u, hu, hz⟩ := (J.two.swap e).right (S.xx e e z) (by rw [fJ_whole]; exact ⟨z, rfl⟩)
      have hz' : S.ss (!e) u = J.two.map e (S.xx e e z) := hz
      have h3 : J.two.map e (S.ss (!e) u) = S.xx e e z := by rw [hz', (J.two.swap e).invol]
      rw [← hz']; exact zoneOf_two J e hu h3
  | .inr _, h, _, _ => h.elim

end Frame

end Paper11
