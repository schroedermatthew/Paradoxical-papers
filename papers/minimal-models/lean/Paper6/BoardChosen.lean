import Paper6.BoardFill
import Paper6.Stages

/-! # Choosing the common marks and labels at a finite stage (§§6.3, 7.2, 8)

Flows are added only after fixing the data common to all row sets.
All later marks are empty. -/

noncomputable section
namespace Paper6.Board
open Classical Function Set Topology TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes
open EdgeValues

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F} {J : ℕ → Shape Γ} {w : ℕ → P.space}
  {S : Finset Γ} {D : Proper S} {E : ℕ → Set B} {X : SubMulAction Γ P.space}
  {H : MarkSetup D P.readings} {t : ℕ → Test Γ B} {n : ℕ}

structure Chosen (H : MarkSetup D P.readings) (J : ℕ → Shape Γ) (E : ℕ → Set B)
    (w : ℕ → P.space) (t : ℕ → Test Γ B) (n : ℕ) extends Input H J E w t B where
  id : ∀ b, base b = b
  empty : ∀ b i, n ≤ i → mark b i = ∅
  nested : ∀ b, Nested J (mark b) n
  sep : ∀ b, Separated D J (mark b) n
  covers : ∀ b, Covers D J (mark b) (sites Γ E b) n
  c : C(B,Labels Γ)
  ec : ∀ (g : Γ) b, c (g • b) = g • c b
  copy : ∀ b i, i < n → ∀ g ∈ mark b i, ∀ k ≤ i, ∀ v ∈ (J i).B,
    c b k (g*v) = (w i).val.2.1 k v
  zero : ∀ b k v, v ∉ protectedAt J (mark b) k n → c b k v = fun _ => false

theorem choose_stage [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B]
    [ContinuousConstSMul Γ B] (hist : H.History J E w t n) (tr : Transport H)
    (hf : Paper1.IsFreeAction Γ B) : Nonempty (Chosen H J E w t n) := by
  let lab : P.space → ℕ → Γ → Bits := fun y k v => y.val.2.1 k v
  have ok : Paper6.Labels.Consistent J (fun i => lab (w i)) n := by
    apply hist.labels lab
    · intro g y k v
      change y.val.2.1 k (g⁻¹⁻¹*v) = _
      rw [inv_inv]
    intro i A x y hy
    rw [tr.copy] at hy
    exact hy.1
  obtain ⟨N,c,v,e,cl,em,cc,ec,h,z⟩ := Paper6.Labels.choose hf hist.data.geo
    hist.data.lists hist.data.clopen (fun _ => false) ok
  refine ⟨⟨⟨ContinuousMap.id B,fun _ _ => rfl,N,cl,e,fun b =>
    valid_finite hist (v b).1 (v b).2.2.1 (em b)⟩,fun _ => rfl,em,
    fun b => (v b).2.1,fun b => (v b).2.2.1,fun b => (v b).2.2.2,
    ⟨c,cc⟩,?_,h,z⟩⟩
  intro g b
  funext k v
  change c (g • b) k v = c b k (g⁻¹*v)
  simpa using ec g b k (g⁻¹*v)

namespace Chosen
variable (u : Chosen H J E w t n)

def flags (b : B) : Marks Γ := fun i v => decide (v ∈ u.mark b i)

theorem flags_eq (b : B) : marks (u.flags b) = u.mark b := by
  ext i v
  simp [flags,marks]

theorem flags_shift (g : Γ) (b : B) : u.flags (g • b) = g • u.flags b := by
  funext i v
  change decide (v ∈ u.mark (g • b) i) = decide (g⁻¹*v ∈ u.mark b i)
  simp [u.shift]

theorem flags_cont : Continuous u.flags := by
  refine continuous_pi fun i => continuous_pi fun v => ?_
  exact continuous_iff_continuousAt.mpr fun b => by
    apply ContinuousAt.congr (f := fun _ => u.flags b i v) continuousAt_const
    by_cases e : v ∈ u.mark b i
    · exact Filter.mem_of_superset ((u.cl i v).isOpen.mem_nhds e)
        fun z hz => by simp [flags,e,show v ∈ u.mark z i from hz]
    exact Filter.mem_of_superset ((u.cl i v).compl.isOpen.mem_nhds e)
      fun z hz => by simp [flags,e,show v ∉ u.mark z i from hz]

theorem solves (fill : Filler H) (b : B) (k : ℕ) : ∃ f, u.Solves k b f :=
  fill.one (u.valid b) k

theorem point (tr : Transport H) (stage : (X : Set P.space) = H.stage J E w n)
    (b : B) (f : Flows Γ F) (ok : ∀ k, u.Solves k b (f k)) :
    ∃ x : X, x.val.val = ((b,u.flags b),u.c b,f) := by
  let y : P.space := ⟨((b,u.flags b),u.c b,f),fun k => u.id b ▸ (ok k).1⟩
  suffices hy : y ∈ X from ⟨⟨y,hy⟩,rfl⟩
  change y ∈ (X : Set P.space)
  rw [stage]
  have mk : P.readings.mark y = u.mark b := u.flags_eq b
  have a := u.valid b
  refine ⟨?_,mk.symm ▸ u.nested b,mk.symm ▸ u.sep b,?_⟩
  · intro i hi g hg
    rw [mk] at hg
    have ad : g ∈ sites Γ E b i := by rw [← u.id b]; exact a.adm i hg
    refine ⟨ad,ad,?_⟩
    rw [tr.copy]
    constructor
    · intro k hk v hv
      change u.c b k (g⁻¹⁻¹*v) = _
      rw [inv_inv]
      exact u.copy b i hi g hg k hk v hv
    intro k hk v s hs
    change f k (g⁻¹⁻¹*v) s = _
    rw [inv_inv]
    refine ((ok k).2 _ _ ?_).trans (a.copy tr hk hg v s hs)
    have e := a.transfer_slot tr (x := g*v) (s := s) (g := g) (i := i)
      ⟨hk,hg,by rwa [inv_mul_cancel_left]⟩
    exact e.imp (fun hv => mem_iUnion.mpr ⟨n,i,hk,hi,g,hg,hv⟩)
      (fun hv => mem_iUnion.mpr ⟨n,i,hk,hi,g,hg,hv⟩)
  · rw [mk]
    exact u.covers b

end Chosen
end Paper6.Board
