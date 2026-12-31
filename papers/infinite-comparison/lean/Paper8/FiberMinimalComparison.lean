import Paper8.FiberSurplus
import Paper8.FiberIteration
import Paper8.FiberLocal

/-! §8.6. Direct proof of the minimal zero-dimensional comparison
input. The surplus gives arbitrarily many sources into a fixed
number of copies. Tag the last return move to the target, then
remove all tags by clopen comparison. -/

open Set TopologicalSpace
namespace Paper8.Fiber
open Selection
variable {H Z W : Type} [Group H] [MetricSpace Z] [CompactSpace Z]
    [ZeroDimensionalSpace Z] [MulAction H Z] [ContinuousConstSMul H Z]
    [Fintype W] {V : Set Z}

theorem final_pack (p : Packing H Z (W ⊕ Unit) W) (hm : MulAction.IsMinimal H Z)
    (hv : IsOpen V) (hne : V.Nonempty) :
    ∃ k : ℕ, Pack H (fun _ : Unit => V) (3^k) (2^k) := by
  obtain ⟨D,hd⟩ := exists_return_cover ((minimal_iff_hits H Z).mp hm) hv hne
  let U (d : D) := (fun x : Z => d.val • x) ⁻¹' V
  have cov (x : Z) : ∃ d, x ∈ U d := by
    obtain ⟨d,hd,h⟩ := hd x
    exact ⟨⟨d,hd⟩,h⟩
  obtain ⟨f,hl,hit⟩ := clopen_pick U
    (fun d => hv.preimage (continuous_const_smul d.val)) cov
  let k := Fintype.card (W × D)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show k ≤ Fintype.card (Fin (2^k)) by rw [Fintype.card_fin]; exact Nat.lt_two_pow_self.le)
  let endMove (w : W) (x : Z) := ((f x).val, (), e (w,f x))
  have lc (w : W) : IsLocallyConstant (endMove w) :=
    hl.comp (fun d => (d.val,(),e (w,d)))
  have inj (u w : W) (x y : Z) (lab : (endMove u x).2 = (endMove w y).2)
      (eq : (endMove u x).1 • x = (endMove w y).1 • y) : u = w ∧ x = y := by
    have h : (u,f x) = (w,f y) := e.injective (congrArg Prod.snd lab)
    change (f x).val • x = (f y).val • y at eq
    rw [show f x = f y from congrArg Prod.snd h] at eq
    exact ⟨congrArg Prod.fst h,smul_left_cancel _ eq⟩
  obtain ⟨r⟩ := p.iterate (3^k)
  obtain ⟨q,hq⟩ := r.follow ⟨endMove,lc,inj⟩
  refine ⟨k,pack_of_steps q ?_⟩
  intro i x
  obtain ⟨j,y,eq⟩ := hq i x
  rw [eq]
  exact hit y

/-- Minimal comparison of compact zero-dimensional amenable actions
without invariant probabilities, as used in Corollary 9. -/
theorem minimal_comparison (H : Type) [Group H] : LMWMinimal H := by
  intro Z met compact nonempty zero act cont meas bor hm ha hn V hv hne
  obtain ⟨W,fw,g,live,lc,big⟩ := arrows hn
  obtain ⟨p⟩ := compress_arrows g live lc big
  obtain ⟨k,h⟩ := final_pack p hm hv hne
  obtain ⟨I,fi,U,a,g,b,c,op,cov,_,into,sep⟩ :=
    Pack.reduce_open (clopen_comparison H) ha k h
  refine ⟨I,fi,U,g,fun i => (op i).2,?_,into,?_⟩
  · intro x
    obtain ⟨i,_,hi⟩ := cov 0 x
    exact ⟨i,hi⟩
  · exact fun i j x y => sep i j x y (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end Paper8.Fiber
