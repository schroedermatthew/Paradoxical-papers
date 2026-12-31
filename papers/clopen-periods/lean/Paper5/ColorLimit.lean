import Mathlib.Topology.Category.LightProfinite.Injective
import Paper5.Period
import Paper1.ClopenCover

/-!
# Preservation at a decreasing intersection (§§10.5 and 12.4)

Ambient extensions lift every integral difference equation from the
intersection. For finite-valued charges an ultrafilter on the stage
indices makes a simultaneous choice of limits.
-/

namespace Paper5

open Set Filter

namespace StageLimit

variable {Γ W : Type*} [Group Γ] [TopologicalSpace W] [MulAction Γ W]
  [ContinuousConstSMul Γ W]

/-- Restriction of an ambient function to an invariant subspace. -/
def res (Y : SubMulAction Γ W) (f : C(W, ℤ)) : C(Y, ℤ) :=
  ⟨fun y => f y.1, f.continuous.comp continuous_subtypeVal⟩

variable [CompactSpace W] [T2Space W] [TotallyDisconnectedSpace W]
  {X : SubMulAction Γ W} {Y : ℕ → SubMulAction Γ W}

omit [ContinuousConstSMul Γ W] in
/-- A finite partition into fibers extends across a closed embedding. -/
theorem extend_int (hX : IsClosed (X : Set W)) (f : C(X, ℤ)) :
    ∃ F : C(W, ℤ), res X F = f := by
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hX.isCompact
  let S := insert (0 : ℤ) (range f)
  let _ : Finite S := ((isCompact_range f.continuous).finite_of_discrete.insert 0).to_subtype
  let t : X → S := fun x => ⟨f x, mem_insert_of_mem _ (mem_range_self x)⟩
  obtain ⟨g, hg, _, he⟩ := Profinite.exists_lift_of_finite_of_injective_of_surjective
    (fun x : X => x.1) continuous_subtypeVal Subtype.val_injective
    (fun _ : S => ()) (fun _ => ⟨⟨0, mem_insert _ _⟩, rfl⟩)
    t (f.continuous.subtype_mk _) (fun _ => ()) continuous_const rfl
  exact ⟨⟨fun w => (g w).1, continuous_subtypeVal.comp hg⟩,
    ContinuousMap.ext (fun x => congrArg Subtype.val (congrFun he x))⟩

theorem lift_difference (hX : IsClosed (X : Set W)) {f : C(X, ℤ)}
    (hf : f ∈ differences Γ X) :
    ∃ F ∈ differences Γ W, res X F = f := by
  induction hf using AddSubgroup.closure_induction with
  | mem f h =>
    obtain ⟨g, h, rfl⟩ := h
    obtain ⟨H, rfl⟩ := extend_int hX h
    exact ⟨H - pull g H, sub_pull_mem _ _, rfl⟩
  | zero => exact ⟨0, (differences Γ W).zero_mem, rfl⟩
  | add _ _ _ _ ih ij =>
    obtain ⟨F, hF, rfl⟩ := ih
    obtain ⟨G, hG, rfl⟩ := ij
    exact ⟨F + G, (differences Γ W).add_mem hF hG, rfl⟩
  | neg _ _ ih =>
    obtain ⟨F, hF, rfl⟩ := ih
    exact ⟨-F, (differences Γ W).neg_mem hF, rfl⟩

omit [ContinuousConstSMul Γ W] [T2Space W] [TotallyDisconnectedSpace W] in
/-- Any two ambient functions agreeing on the limit agree on a tail. -/
theorem eventually_equal (hY : ∀ n, IsClosed (Y n : Set W))
    (hdec : ∀ n, (Y (n + 1) : Set W) ⊆ (Y n : Set W))
    (hlim : (X : Set W) = ⋂ n, (Y n : Set W)) {F G : C(W, ℤ)}
    (he : res X F = res X G) :
    ∀ᶠ n in atTop, res (Y n) F = res (Y n) G := by
  let D := {w | F w ≠ G w}
  have hD : IsClosed D :=
    (isClosed_discrete {p : ℤ × ℤ | p.1 ≠ p.2}).preimage (F.continuous.prodMk G.continuous)
  have hdis : ∃ n, ¬((Y n : Set W) ∩ D).Nonempty := by
    by_contra! hn
    obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (Y n : Set W) ∩ D)
      (fun n => inter_subset_inter (hdec n) (Subset.refl _)) hn
      ((hY 0).inter hD).isCompact (fun n => (hY n).inter hD)
    have hwX : w ∈ (X : Set W) := by
      rw [hlim]
      exact mem_iInter.mpr fun i => (mem_iInter.mp hw i).1
    exact (mem_iInter.mp hw 0).2 (DFunLike.congr_fun he ⟨w, hwX⟩)
  obtain ⟨n, hn⟩ := hdis
  have ha : Antitone (fun i => (Y i : Set W)) := antitone_nat_of_succ_le hdec
  filter_upwards [eventually_ge_atTop n] with m hm
  ext w
  by_contra h
  exact hn ⟨w.1, ha hm w.2, h⟩

/-- Every constant equation on the intersection already holds at all
sufficiently large stages. -/
theorem eventually_period_dvd (hY : ∀ n, IsClosed (Y n : Set W))
    (hdec : ∀ n, (Y (n + 1) : Set W) ⊆ (Y n : Set W))
    (hlim : (X : Set W) = ⋂ n, (Y n : Set W)) (m : ℕ) (hm : period Γ X ∣ m) :
    ∀ᶠ n in atTop, period Γ (Y n) ∣ m := by
  obtain ⟨F, hF, h⟩ := lift_difference (show IsClosed (X : Set W) by
    rw [hlim]; exact isClosed_iInter hY) ((period_dvd_nat Γ X m).mp hm)
  have he : res X F = res X (m • (1 : C(W, ℤ))) := h
  filter_upwards [eventually_equal hY hdec hlim he] with n hn
  apply (period_dvd_nat Γ (Y n) m).mpr
  change res (Y n) (m • (1 : C(W, ℤ))) ∈ differences Γ (Y n)
  rw [← hn]
  exact differences_pullback (Γ := Γ)
    (⟨fun w : Y n => w.1, continuous_subtypeVal⟩ : C(Y n, W)) (fun _ _ => rfl) hF

/-- In particular, the period is eventually exactly the period of the
intersection, including the infinite case. -/
theorem eventually_period (hY : ∀ n, IsClosed (Y n : Set W))
    (hdec : ∀ n, (Y (n + 1) : Set W) ⊆ (Y n : Set W))
    (hlim : (X : Set W) = ⋂ n, (Y n : Set W)) :
    ∀ᶠ n in atTop, period Γ (Y n) = period Γ X := by
  filter_upwards [eventually_period_dvd hY hdec hlim _ dvd_rfl] with n hn
  have sub : (X : Set W) ⊆ (Y n : Set W) := by rw [hlim]; exact iInter_subset _ _
  let p : C(X, Y n) :=
    ⟨fun x => ⟨x.1, sub x.2⟩, continuous_subtypeVal.subtype_mk _⟩
  exact Nat.dvd_antisymm hn (period_dvd_of_map p (fun (_ : Γ) _ => rfl))

theorem period_of_stages (hY : ∀ n, IsClosed (Y n : Set W))
    (hdec : ∀ n, (Y (n + 1) : Set W) ⊆ (Y n : Set W))
    (hlim : (X : Set W) = ⋂ n, (Y n : Set W))
    {k : ℕ} (hk : ∀ n, k ∣ period Γ (Y n)) (hu : period Γ X ∣ k) :
    period Γ X = k := by
  obtain ⟨n, hn⟩ := (eventually_period hY hdec hlim).exists
  exact Nat.dvd_antisymm hu (hn ▸ hk n)

/-- Finite coefficient groups, including `ZMod m` for positive `m`. Every
function on the limit has an ambient extension, and all extensions yield
the same value along the chosen ultrafilter. -/
theorem charge_of_stages (hY : ∀ n, IsClosed (Y n : Set W))
    (hdec : ∀ n, (Y (n + 1) : Set W) ⊆ (Y n : Set W))
    (hlim : (X : Set W) = ⋂ n, (Y n : Set W))
    {R : Type*} [AddCommGroup R] [One R] [Finite R]
    (μ : ∀ n, Charge Γ (Y n) R) : Nonempty (Charge Γ X R) := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hX : IsClosed (X : Set W) := by rw [hlim]; exact isClosed_iInter hY
  choose E hE using extend_int hX
  have chosen (f : C(X, ℤ)) : ∃ r : R, ∀ᶠ n in U,
      (μ n).val (res (Y n) (E f)) = r :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ => ⟨_, rfl⟩)
  choose L hL using chosen
  have agree (F : C(W, ℤ)) : ∀ᶠ n in U, (μ n).val (res (Y n) F) = L (res X F) := by
    have h := (eventually_equal hY hdec hlim (hE (res X F))).filter_mono
      (Ultrafilter.of_le atTop)
    filter_upwards [h, hL (res X F)] with n hn hr
    rw [← hn]
    exact hr
  have add (f g : C(X, ℤ)) : L (f + g) = L f + L g := by
    obtain ⟨F, rfl⟩ := extend_int hX f
    obtain ⟨G, rfl⟩ := extend_int hX g
    obtain ⟨n, h, hf, hg⟩ := ((agree (F + G)).and ((agree F).and (agree G))).exists
    change L (res X (F + G)) = _
    rw [← h, ← hf, ← hg]
    exact map_add (μ n).val (res (Y n) F) (res (Y n) G)
  have zero : L 0 = 0 := by
    obtain ⟨n, h⟩ := (agree 0).exists
    exact h.symm.trans (map_zero (μ n).val)
  refine ⟨{ val := { toFun := L, map_zero' := zero, map_add' := add }, unit := ?_, inv := ?_ }⟩
  · obtain ⟨n, h⟩ := (agree 1).exists
    exact h.symm.trans (μ n).unit
  · intro g f
    obtain ⟨F, rfl⟩ := extend_int hX f
    obtain ⟨n, h, hf⟩ := ((agree (pull g F)).and (agree F)).exists
    exact h.symm.trans (((μ n).inv g (res (Y n) F)).trans hf)

end StageLimit
end Paper5
