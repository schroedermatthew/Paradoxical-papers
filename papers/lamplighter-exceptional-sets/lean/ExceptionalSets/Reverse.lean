import ExceptionalSets.Move

/-! §4. Reversing and repeating a choice of words. -/
noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p} {P : Program p}
variable {s k m : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

theorem Near.comp (a : Near s f) (b : Near s g) : Near s (f ∘ g) :=
  fun x => by simpa only [Function.comp_apply,same_ball (b x)] using a (g x)

theorem Near.iter (a : Near s f) (n : ℕ) : Near s (f^[n]) := by
  induction n with
  | zero => exact fun x => rfl
  | succ n ih => rw [Function.iterate_succ']; exact a.comp ih

theorem Move.inverse {r : ℕ} (h : Move T P s D f k) (st : Stable r D) (fix : Near r f)
    (rgt : Function.RightInverse g f) :
    Move T P s D g k := by
  obtain ⟨hf,v,hv,hw⟩ := h
  have hg : Isometry g := by
    apply Isometry.of_dist_eq
    intro x y
    rw [← hf.dist_eq (g x) (g y),rgt x,rgt y]
  refine ⟨hg,fun j => v j ∘ g,fun j => (hv j).comp hg,fun x => ?_⟩
  obtain ⟨w,a,ha,ok,pref⟩ := hw (g x)
  refine ⟨w.rev,fun i => a (w.len-i),?_,?_,fun y hy => ?_⟩
  · intro i hi j hj eq
    change i ≤ w.len at hi
    change j ≤ w.len at hj
    have e := ha (show w.len-i ≤ w.len by omega) (show w.len-j ≤ w.len by omega) eq
    omega
  · intro y hy
    have t := pref (g y) ((metric_ball hg).mpr hy)
    have eq : (w.atTime w.len).symm y = g y :=
      (w.atTime w.len).symm_apply_eq.mpr (t.1.trans (rgt y)).symm
    rw [Path.edges_rev,eq]
    exact P.reverse (ok _ ((metric_ball hg).mpr hy))
  have act := pref (g y) ((metric_ball hg).mpr hy)
  have eq : (w.atTime w.len).symm y = g y :=
    (w.atTime w.len).symm_apply_eq.mpr (act.1.trans (rgt y)).symm
  have back : g y ∈ ball r y := by
    have t := fix (g y)
    rw [rgt y] at t
    exact (show PadicInt.toZModPow r y = PadicInt.toZModPow r (g y) from t).symm
  refine ⟨by rw [Path.rev_end,eq],fun i _ => ?_⟩
  obtain ⟨b,d,e⟩ := act.2 (w.len-i) (Nat.sub_le _ _)
  simp only [Path.rev,Homeomorph.trans_apply,eq]
  exact ⟨b,st back d,e⟩

theorem Move.repeatPos {r : ℕ} (h : Move T P s D f k) (st : Stable r D) (fix : Near r f)
    (n : ℕ) (pos : 0 < n) : Move T P s D (f^[n]) (n*k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · simpa [hn] using h
    rw [Function.iterate_succ',Nat.succ_mul]
    exact (ih (by omega)).join h st (fix.iter _)

theorem Move.nil (h : Move T P s D f k) : Move T P s D id k := by
  obtain ⟨_,_,_,hw⟩ := h
  refine ⟨isometry_id,fun _ => id,fun _ => isometry_id,fun x => ?_⟩
  obtain ⟨w,a,ha,ok,pref⟩ := hw x
  refine ⟨Path.nil _,a,ha.mono (Iic_subset_Iic.mpr (Nat.zero_le _)),fun _ _ => P.idle,fun y hy =>
    ⟨rfl,fun i hi => ?_⟩⟩
  have e := (pref y hy).2 0 (Nat.zero_le _)
  have z : i = 0 := Nat.eq_zero_of_le_zero hi
  rw [w.start] at e
  exact ⟨z.symm ▸ e.1,e.2.1,rfl⟩

end ExceptionalSets
