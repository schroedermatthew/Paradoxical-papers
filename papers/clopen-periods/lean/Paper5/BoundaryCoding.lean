import Paper5.Boundary

/-!
# Coding and rigidity for free boundaries

A clopen decomposition into generator pairs determines a continuous map
to the boundary. Its successive letters record which piece contains the
point after each inverse move. This applies to both scales of Lemma 11.
-/

namespace Paper5.Boundary

open Paper4 Topology Filter

variable {κ X : Type*} [TopologicalSpace X]

/-- Read all the letters from a first-letter partition with the cancellation law. -/
theorem code_first (ρ : FreeGroup κ →* Equiv.Perm X)
    (hc : ∀ l : κ × Bool, Continuous (ρ (FreeGroup.mk [l]) : X → X))
    (f : X → κ × Bool) (hf : IsLocallyConstant f)
    (h : ∀ i x, f (ρ (FreeGroup.of i) x) = (i,true) ↔ f x ≠ (i,false)) :
    ∃ q : C(X, ends κ), (∀ x, (q x).val 0 = some (f x)) ∧
      ∀ g x, q (ρ g x) = g • q x := by
  have step (l : κ × Bool) (x : X) :
      f (ρ (FreeGroup.mk [l]) x) = l ↔ f x ≠ bar l := by
    obtain ⟨i, _ | _⟩ := l
    · change f (ρ (FreeGroup.of i)⁻¹ x) = (i,false) ↔ f x ≠ (i,true)
      have h' := h i (ρ (FreeGroup.of i)⁻¹ x)
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at h'
      rw [Ne, h', not_not]
    · exact h i x
  let T := fun x : X => ρ (FreeGroup.mk [bar (f x)]) x
  have hT : Continuous T := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (hc (bar (f x))).continuousAt.congr
    filter_upwards [hf.eventually_eq x] with y hy
    simp only [T, hy]
  let w : X → Word κ := fun x => ⟨fun n => some (f (T^[n] x)), fun n => by
    refine ⟨(fun e => by cases e), fun l e he => ?_⟩
    obtain rfl := Option.some.inj e
    have he' := Option.some.inj he
    rw [Function.iterate_succ_apply'] at he'
    have hne := (step (bar (f (T^[n] x))) (T^[n] x)).mp he'
    exact hne (bar_bar _).symm⟩
  have hw : Continuous w := by
    rw [Word.continuous_iff]
    intro n a
    exact (((hf.comp_continuous (hT.iterate n)).comp some).isClopen_fiber a).2
  let q : C(X, ends κ) := ⟨fun x => ⟨w x, fun _ => by simp [w]⟩, hw.subtype_mk _⟩
  have letter (l : κ × Bool) (x : X) : q (ρ (FreeGroup.mk [l]) x) = FreeGroup.mk [l] • q x := by
    apply Subtype.ext
    rw [SubMulAction.val_smul, Word.smul_letter]
    change w _ = Word.push l (w x)
    by_cases he : f x = bar l
    · rw [Word.push_of_eq (show w x 0 = some (bar l) from congrArg some he)]
      have e : T x = ρ (FreeGroup.mk [l]) x := by simp [T, he]
      rw [← e]
      apply Word.ext
      intro n
      exact congrArg (fun y => some (f y)) (Function.iterate_succ_apply T n x).symm
    · have hn : w x 0 ≠ some (bar l) := fun e => he (Option.some.inj e)
      rw [Word.push_of_ne hn]
      have h₁ := (step l x).mpr he
      have h₂ : T (ρ (FreeGroup.mk [l]) x) = x := by
        simp only [T, h₁, mk_bar, map_inv]
        exact Equiv.symm_apply_apply _ _
      apply Word.ext
      rintro (_ | n)
      · exact congrArg some h₁
      · change some (f (T^[n+1] _)) = some (f (T^[n] x))
        rw [Function.iterate_succ_apply, h₂]
  refine ⟨q, fun _ => rfl, fun g x => ?_⟩
  induction g using FreeGroup.induction_on generalizing x with
  | one => simp
  | of i => exact letter (i,true) x
  | inv_of i _ => exact letter (i,false) x
  | mul g h hg hh => rw [map_mul, Equiv.Perm.mul_apply, hg, hh, mul_smul]

/-- For Lemma 11 only equivariance of the code is needed. -/
theorem code (ρ : FreeGroup κ →* Equiv.Perm X)
    (hc : ∀ l : κ × Bool, Continuous (ρ (FreeGroup.mk [l]) : X → X))
    (f : X → κ × Bool) (hf : IsLocallyConstant f)
    (h : ∀ i x, f (ρ (FreeGroup.of i) x) = (i,true) ↔ f x ≠ (i,false)) :
    ∃ q : C(X, ends κ), ∀ g x, q (ρ g x) = g • q x := by
  obtain ⟨q,_,hq⟩ := code_first ρ hc f hf h
  exact ⟨q,hq⟩

noncomputable def ray (i : κ) : ends κ := ⟨_, (constantWord_mem i).1⟩

theorem ray_fixed (i : κ) : FreeGroup.of i • ray i = ray i := by
  apply Subtype.ext
  rw [SubMulAction.val_smul]
  change FreeGroup.mk [(i,true)] • constantWord i = constantWord i
  rw [Word.smul_letter, Word.push_of_ne (by simp [constantWord, bar])]
  apply Word.ext
  rintro (_ | _) <;> rfl

theorem prefix_in_open {U : Set (ends κ)} (ho : IsOpen U) {x : ends κ} (hx : x ∈ U) :
    ∃ n, ∀ y : ends κ, (∀ j < n, y.val j = x.val j) → y ∈ U := by
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨n, hn⟩ := Word.exists_prefix_subset hv (w := x.val) hx
  exact ⟨n, fun y hy => hn _ hy⟩

theorem pow_prefix {i : κ} {x : ends κ} (hx : x.val 0 ≠ some (i,false)) (n : ℕ) :
    ∀ j < n, ((FreeGroup.of i ^ n • x : ends κ) : Word κ) j = some (i,true) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ((FreeGroup.of i ^ n • x : ends κ) : Word κ) 0 ≠ some (bar (i,true)) := by
      cases n with
      | zero => simpa [bar] using hx
      | succ n => rw [ih 0 (by omega)]; simp [bar]
    rw [pow_succ', mul_smul, SubMulAction.val_smul]
    change ∀ j < _, (FreeGroup.mk [(i,true)] • (_ : Word κ)) j = _
    rw [Word.smul_letter, Word.push_of_ne hn]
    rintro (_ | j) hj
    · rfl
    · exact ih j (by omega)

theorem tendsto_ray {i : κ} {x : ends κ} (hx : x.val 0 ≠ some (i,false)) :
    Tendsto (fun n : ℕ => FreeGroup.of i ^ n • x) atTop (𝓝 (ray i)) := by
  rw [tendsto_def]
  intro S hs
  obtain ⟨U, hu, ho, h⟩ := mem_nhds_iff.mp hs
  obtain ⟨n, hn⟩ := prefix_in_open ho h
  exact mem_atTop_sets.mpr ⟨n, fun m hm => hu (hn _ fun j hj => pow_prefix hx m j (hj.trans_le hm))⟩

/-- An eventually constant ray with a prescribed terminal letter can be
made to follow any given finite prefix. -/
theorem match_prefix [Nontrivial κ] (i : κ) (n : ℕ) (x : ends κ) :
    ∃ g : FreeGroup κ, ∀ j < n, ((g • ray i : ends κ) : Word κ) j = x.val j := by
  induction n generalizing x with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (x.property 0)
    let t : ends κ := ⟨x.val.tail, fun k => x.property (k + 1)⟩
    have aux : ∃ g : FreeGroup κ,
        ((g • ray i : ends κ) : Word κ) 0 ≠ some (bar l) ∧
        ∀ j < n, ((g • ray i : ends κ) : Word κ) j = t.val j := by
      by_cases hn : n = 0
      · subst n
        obtain ⟨k, hk⟩ := exists_ne l.1
        refine ⟨FreeGroup.mk [(k,true)], ?_, by simp⟩
        rw [SubMulAction.val_smul, Word.smul_letter,
          (first_push _ _).mpr (by simp [ray, constantWord, bar])]
        exact fun e => hk (congrArg Prod.fst (Option.some.inj e))
      · obtain ⟨g, hg⟩ := ih t
        exact ⟨g, by rw [hg 0 (by omega)]; exact x.val.reduced hl, hg⟩
    obtain ⟨g, hg, hp⟩ := aux
    refine ⟨FreeGroup.mk [l] * g, ?_⟩
    rw [mul_smul, SubMulAction.val_smul, Word.smul_letter, Word.push_of_ne hg]
    rintro (_ | j) hj
    · exact hl.symm
    · exact hp j (by omega)

theorem closed_contains_orbit [Nontrivial κ] {S : Set (ends κ)} (hs : IsClosed S)
    (i : κ) (h : ∀ g : FreeGroup κ, g • ray i ∈ S) (x : ends κ) : x ∈ S := by
  by_contra hx
  obtain ⟨n, hn⟩ := prefix_in_open hs.isOpen_compl (x := x) hx
  obtain ⟨g, hg⟩ := match_prefix i n x
  exact hn _ hg (h g)

/-- A continuous self-map commuting with every generator fixes some constant
ray by contraction, hence its entire dense orbit. -/
theorem rigid [Nontrivial κ] (f : C(ends κ, ends κ))
    (hf : ∀ (g : FreeGroup κ) (x : ends κ), f (g • x) = g • f x) (x : ends κ) :
    f x = x := by
  obtain ⟨j⟩ := (inferInstance : Nonempty κ)
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp ((f (ray j)).property 0)
  obtain ⟨i, hi⟩ := exists_ne l.1
  have h₁ : (ray j).val 0 ≠ some (i,false) := by simp [ray, constantWord]
  have h₂ : (f (ray j)).val 0 ≠ some (i,false) := by
    rw [hl]
    exact fun e => hi (congrArg Prod.fst (Option.some.inj e).symm)
  have fix : f (ray i) = ray i := by
    have h := (f.continuous.tendsto _).comp (tendsto_ray h₁)
    simp only [Function.comp_def, hf] at h
    exact tendsto_nhds_unique h (tendsto_ray h₂)
  exact closed_contains_orbit (isClosed_eq f.continuous continuous_id) i
    (fun g => (hf g _).trans (congrArg (g • ·) fix)) x

end Paper5.Boundary
