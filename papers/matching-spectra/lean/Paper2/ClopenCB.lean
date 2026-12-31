import Paper2.Coverage

/-!
# The clopen Cantor–Bernstein argument of §2.1

A partial instruction row records a map at the source and its inverse at
the target. Work directly on the copied vertices. For the injections f and g
from the two sides, choose f on U and its inverse on f(U), where U is the
increasing union of the finite stages starting at X \ g(Y). Elsewhere use g
and its inverse. Each finite stage gives locally constant instructions. Only
the limiting instructions are required to agree at the two ends.
-/

noncomputable section
open Classical Filter Topology

namespace Paper2.Graph
variable {V I : Type*} [TopologicalSpace V] {k : ℕ} {G : Graph V I}
  {u v : V → PartialInstructions I k}

namespace ClopenCB

variable {A : Set V} {S T : Set (V × Fin k)} {x : V} {a b : Fin k} {i : I}

/-- Image of a set of copies, tested using the inverse instructions. -/
def move (G : Graph V I) (u : V → PartialInstructions I k) (S : Set (V × Fin k)) :
    Set (V × Fin k) :=
  {p | ∃ i b, u p.1 p.2 = some (i,b) ∧ (G.turn i p.1,b) ∈ S}

theorem mem_move (h : u x a = some (i,b)) :
    (x,a) ∈ move G u S ↔ (G.turn i x,b) ∈ S := by
  constructor
  · rintro ⟨j,c,hj,hs⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans hj))
    exact hs
  · exact fun hs => ⟨i,b,h,hs⟩

theorem mem_move_iff (hu : G.Covers A u) (h : u x a = some (i,b)) :
    (G.turn i x,b) ∈ move G u S ↔ (x,a) ∈ S := by
  rw [mem_move (hu.back _ _ _ _ h),G.invol]

theorem move_side (hu : G.Covers A u) (hA : G.IsSide A) (hs : S ⊆ Prod.fst ⁻¹' A) :
    move G u S ⊆ Prod.fst ⁻¹' Aᶜ := by
  rintro ⟨x,a⟩ ⟨i,b,h,hb⟩
  exact (hA x i (hu.active _ _ _ _ h)).mp (hs hb)

theorem move_mono (h : S ⊆ T) : move G u S ⊆ move G u T := by
  rintro p ⟨i,b,hi,hb⟩
  exact ⟨i,b,hi,h hb⟩

theorem move_iUnion {J : Sort*} (s : J → Set (V × Fin k)) :
    move G u (⋃ n, s n) = ⋃ n, move G u (s n) := by
  ext p
  simp only [move,Set.mem_ofPred_eq,Set.mem_iUnion]
  constructor
  · rintro ⟨i,b,h,n,hn⟩
    exact ⟨n,i,b,h,hn⟩
  · rintro ⟨n,i,b,h,hn⟩
    exact ⟨i,b,h,n,hn⟩

private theorem eval_lc (lu : IsLocallyConstant u) :
    IsLocallyConstant (fun p : V × Fin k => u p.1 p.2) :=
  (lu.comp_continuous continuous_fst).comp₂
    ((IsLocallyConstant.iff_continuous _).mpr continuous_snd) (fun r a => r a)

theorem move_clopen [Fintype I] (lu : IsLocallyConstant u) (hs : IsClopen S) :
    IsClopen (move G u S) := by
  have eq : move G u S = ⋃ i, ⋃ b,
      {p : V × Fin k | u p.1 p.2 = some (i,b)} ∩
        (fun p => (G.turn i p.1,b)) ⁻¹' S := by
    ext p
    simp [move]
  rw [eq]
  exact isClopen_iUnion_of_finite fun i => isClopen_iUnion_of_finite fun b =>
    ((eval_lc lu).isClopen_fiber (some (i,b))).inter
      (hs.preimage (((G.turn i).continuous.comp continuous_fst).prodMk continuous_const))

/-- X \ g(Y). Every copy on the right is covered by g. -/
def start (v : V → PartialInstructions I k) : Set (V × Fin k) :=
  {p | v p.1 p.2 = none}

/-- U₀ = X \ g(Y) and Uₙ₊₁ = U₀ ∪ g(f(Uₙ)). -/
def stage (G : Graph V I) (u v : V → PartialInstructions I k) : ℕ → Set (V × Fin k)
  | 0 => start v
  | n+1 => start v ∪ move G v (move G u (stage G u v n))

def limitSet (G : Graph V I) (u v : V → PartialInstructions I k) : Set (V × Fin k) :=
  ⋃ n, stage G u v n

/-- The finite union of the first n+1 iterates of g ∘ f in the paper. -/
theorem stage_eq (n : ℕ) :
    stage G u v n = ⋃ j ≤ n, (move G v ∘ move G u)^[j] (start v) := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    rw [stage,ih,move_iUnion,move_iUnion]
    ext p
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (h | ⟨j,h⟩)
      · exact ⟨0,Nat.zero_le _,h⟩
      · rw [move_iUnion,move_iUnion] at h
        obtain ⟨hj,h⟩ := Set.mem_iUnion.mp h
        exact ⟨j+1,Nat.succ_le_succ hj,by rw [Function.iterate_succ_apply']; exact h⟩
    · rintro ⟨_ | j,hj,h⟩
      · exact Or.inl h
      · refine Or.inr ⟨j,?_⟩
        rw [move_iUnion,move_iUnion]
        rw [Function.iterate_succ_apply'] at h
        exact Set.mem_iUnion.mpr ⟨Nat.le_of_succ_le_succ hj,h⟩

theorem stage_mono : Monotone (stage G u v) := by
  intro m n h
  rw [stage_eq,stage_eq]
  exact Set.iUnion₂_mono' fun j hj => ⟨j,hj.trans h,Set.Subset.rfl⟩

theorem stage_clopen [Fintype I] (lu : IsLocallyConstant u) (lv : IsLocallyConstant v)
    (n : ℕ) : IsClopen (stage G u v n) := by
  have h : IsClopen (start v) := (eval_lc lv).isClopen_fiber none
  induction n with
  | zero => exact h
  | succ _ ih => exact h.union (move_clopen lv (move_clopen lu ih))

theorem stage_left (hu : G.Covers G.left u) (hv : G.Covers G.leftᶜ v)
    (n : ℕ) : stage G u v n ⊆ Prod.fst ⁻¹' G.left := by
  have hs : start v ⊆ Prod.fst ⁻¹' G.left := by
    rintro ⟨x,a⟩ (h : v x a = none)
    by_contra hx
    obtain ⟨i,b,hb⟩ := hv.source x hx a
    simp [h] at hb
  induction n with
  | zero => exact hs
  | succ _ ih =>
    apply Set.union_subset hs
    simpa only [compl_compl] using
      move_side hv G.right_isSide (move_side hu G.left_isSide ih)

theorem limit_left (hu : G.Covers G.left u) (hv : G.Covers G.leftᶜ v) :
    limitSet G u v ⊆ Prod.fst ⁻¹' G.left :=
  Set.iUnion_subset (stage_left hu hv)

/-- The two parts of this union are disjoint since the first has no g instruction. -/
theorem limit_eq :
    limitSet G u v = start v ∪ move G v (move G u (limitSet G u v)) := by
  unfold limitSet
  rw [move_iUnion,move_iUnion]
  ext p
  simp only [Set.mem_iUnion,Set.mem_union]
  constructor
  · rintro ⟨_ | n,h⟩
    · exact Or.inl h
    · exact h.elim Or.inl (fun hg => Or.inr ⟨n,hg⟩)
  · rintro (h | ⟨n,h⟩)
    · exact ⟨0,h⟩
    · exact ⟨n+1,Or.inr h⟩

/-- X \ U = g(Y \ f(U)), using the reverse instructions of g. -/
theorem complement_eq (hv : G.Covers G.leftᶜ v) :
    (Prod.fst ⁻¹' G.left) \ limitSet G u v =
      move G v ((Prod.fst ⁻¹' G.leftᶜ) \ move G u (limitSet G u v)) := by
  ext ⟨x,a⟩
  have he := Set.ext_iff.mp (limit_eq (G := G) (u := u) (v := v)) (x,a)
  cases hp : v x a with
  | none =>
    constructor
    · exact fun h => (h.2 (he.mpr (Or.inl hp))).elim
    · rintro ⟨i,b,h,_⟩
      simp [hp] at h
  | some q =>
    obtain ⟨i,b⟩ := q
    rw [Set.mem_sdiff,he,Set.mem_union,mem_move hp,mem_move hp,Set.mem_sdiff]
    simp [start,hp,G.changes i x (hv.active _ _ _ _ hp)]

/-- S and its partners are precisely the copies using the first instruction. -/
def marked (G : Graph V I) (u : V → PartialInstructions I k) (S : Set (V × Fin k)) :=
  S ∪ move G u S

theorem marked_both (hu : G.Covers A u) (h : u x a = some (i,b)) :
    (x,a) ∈ marked G u S ↔ (G.turn i x,b) ∈ marked G u S := by
  rw [marked,Set.mem_union,Set.mem_union,mem_move h,mem_move_iff hu h,or_comm]

theorem unmarked (hu : G.Covers G.left u) (hv : G.Covers G.leftᶜ v) :
    (marked G u (limitSet G u v))ᶜ =
      marked G v ((Prod.fst ⁻¹' G.leftᶜ) \ move G u (limitSet G u v)) := by
  unfold marked
  rw [← complement_eq hv]
  ext p
  have hl : p ∈ limitSet G u v → p.1 ∈ G.left := fun hp => limit_left hu hv hp
  have hr : p ∈ move G u (limitSet G u v) → p.1 ∉ G.left :=
    fun hp => move_side hu G.left_isSide (limit_left hu hv) hp
  simp only [Set.mem_compl_iff,Set.mem_union,Set.mem_sdiff,Set.mem_preimage]
  tauto

/-- Membership in the increasing clopens Uₙ ∪ f(Uₙ) eventually agrees
with membership in U ∪ f(U) at every copy. -/
theorem marked_eventually (p : V × Fin k) :
    ∀ᶠ n in atTop, p ∈ marked G u (stage G u v n) ↔ p ∈ marked G u (limitSet G u v) := by
  have mono : Monotone (fun n => marked G u (stage G u v n)) :=
    fun _ _ h => Set.union_subset_union (stage_mono h) (move_mono (stage_mono h))
  have he : marked G u (limitSet G u v) = ⋃ n, marked G u (stage G u v n) := by
    unfold marked limitSet
    rw [move_iUnion,Set.iUnion_union_distrib]
  rw [he]
  by_cases h : p ∈ ⋃ n, marked G u (stage G u v n)
  · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp h
    exact (eventually_ge_atTop m).mono fun _ hn => iff_of_true (mono hn hm) h
  exact Eventually.of_forall fun n => iff_of_false (fun hn => h (Set.mem_iUnion.mpr ⟨n,hn⟩)) h

def pick (u v : V → PartialInstructions I k) (B : Set (V × Fin k)) (x : V) (a : Fin k) :=
  if (x,a) ∈ B then u x a else v x a

/-- This includes the finite approximations. Every copy receives an instruction,
even though the two ends need not yet agree. -/
theorem total (hu : G.Covers G.left u) (h₀ : start v ⊆ S) (hs : S ⊆ Prod.fst ⁻¹' G.left) :
    ∃ p : V → Instructions I k, ∀ x a, pick u v (marked G u S) x a = some (p x a) := by
  suffices h : ∀ x a, ∃ q, pick u v (marked G u S) x a = some q by
    choose p hp using h
    exact ⟨p,hp⟩
  intro x a
  unfold pick
  split
  next h =>
    rcases h with h | ⟨i,b,h,_⟩
    · obtain ⟨i,b,he⟩ := hu.source x (hs h) a
      exact ⟨(i,b),he⟩
    · exact ⟨(i,b),h⟩
  next h =>
    cases he : v x a with
    | none => exact (h (Or.inl (h₀ he))).elim
    | some q => exact ⟨q,rfl⟩

theorem pick_lc (lu : IsLocallyConstant u) (lv : IsLocallyConstant v) (hs : IsClopen S)
    {p : V → Instructions I k} (hp : ∀ x a, pick u v S x a = some (p x a)) :
    IsLocallyConstant p := by
  have h : IsLocallyConstant (pick u v S) := locallyConstant_pi fun a =>
    lc_if (hs.preimage (continuous_id.prodMk (continuous_const (y := a))))
      (lu.comp fun r => r a) (lv.comp fun r => r a)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [h.eventually_eq x] with y he
  funext a
  exact Option.some.inj ((hp y a).symm.trans ((congrFun he a).trans (hp x a)))

/-- At the limit f agrees at the two marked ends and g agrees at the two
unmarked ends. -/
theorem matching (hu : G.Covers G.left u) (hv : G.Covers G.leftᶜ v)
    {p : V → Instructions I k}
    (hp : ∀ x a, pick u v (marked G u (limitSet G u v)) x a = some (p x a)) :
    G.IsMatching p := by
  constructor
  · intro x a
    have h := hp x a
    unfold pick at h
    split at h
    · exact hu.active x a _ _ h
    · exact hv.active x a _ _ h
  · intro x a
    apply Option.some.inj
    rw [← hp]
    have h := hp x a
    unfold pick at h ⊢
    split at h
    next hx =>
      have hy := (marked_both hu h).mp hx
      rw [ite_eq_left hy]
      exact hu.back _ _ _ _ h
    next hx =>
      change (x,a) ∈ (marked G u (limitSet G u v))ᶜ at hx
      rw [unmarked hu hv] at hx
      have hy := (marked_both hv h).mp hx
      rw [← unmarked hu hv] at hy
      rw [ite_eq_right (show (_,_) ∉ marked G u (limitSet G u v) from hy)]
      exact hv.back _ _ _ _ h

end ClopenCB

variable [Fintype I]

open ClopenCB in
/-- **§2.1.** Two clopen injections along edges, one covering each prescribed
side, give a perfect matching with Baire class one instructions. -/
theorem baire_of_covers (hu : G.Covers G.left u) (hv : G.Covers G.leftᶜ v)
    (lu : IsLocallyConstant u) (lv : IsLocallyConstant v) :
    ∃ p : V → Instructions I k, G.IsMatching p ∧ BaireOne p := by
  have base (n : ℕ) : start v ⊆ stage G u v n := stage_mono (Nat.zero_le n)
  have h₀ : start v ⊆ limitSet G u v := Set.subset_iUnion (stage G u v) 0
  obtain ⟨p,hp⟩ := total hu h₀ (limit_left hu hv)
  choose approx ha using fun n => total hu (base n) (stage_left hu hv n)
  refine ⟨p,matching hu hv hp,approx,fun n => ?_,fun x => ?_⟩
  · have hc := stage_clopen (G := G) lu lv n
    exact pick_lc lu lv (hc.union (move_clopen lu hc)) (ha n)
  · filter_upwards [eventually_all.mpr (fun a =>
      marked_eventually (G := G) (u := u) (v := v) (x,a))] with n hn
    funext a
    apply Option.some.inj
    rw [← ha, ← hp]
    simp only [pick,hn a]

/-- The same conclusion in the capacity and load notation of Proposition 2. -/
theorem baire_of_clopen_offers {a b : V → I → ℕ}
    (ha : G.Offers G.left a k) (hb : G.Offers G.leftᶜ b k) :
    k ∈ G.baireSpectrum := by
  obtain ⟨u,hu,lu⟩ := (offers_iff_covers G.left_isSide k).mp ⟨a,ha⟩
  obtain ⟨v,hv,lv⟩ := (offers_iff_covers G.right_isSide k).mp ⟨b,hb⟩
  exact (G.baireSpectrum_iff k).mpr (baire_of_covers hu hv lu lv)

end Paper2.Graph
