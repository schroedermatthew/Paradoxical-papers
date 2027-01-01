import PolycyclicQuotients.Chains
import SolvableProof.Kernel

/-! # Tractable normal subgroups

The class `Charts.Kernel` states the two properties (K1) and (K2) of Section 4.2. Abelian normal
subgroups have them (`Kernel.of_comm`). Lemmas 8 and 9 give them for the locally finite normal
subgroups with a slow series. -/

noncomputable section
namespace PolycyclicQuotients
open scoped Classical Pointwise commutatorElement
open Factors FiniteSeries FiniteSeries.Paint
open SolvableHyperfinite.Charts (Kernel Suffices)

variable {G : Type} [Group G]

/-- No auxiliary families are needed for a finite subgroup. -/
theorem suffices_finite {A D : Subgroup G} (fin : (↑D : Set G).Finite) :
    Suffices A D 0 := by
  intro F S hF
  refine ⟨fin.toFinset,∅,fun g hg => fin.mem_toFinset.mp hg,
    fun g hg => absurd hg (Finset.notMem_empty g),fun X _ Y _ f => ?_⟩
  obtain ⟨rep,reads,mem,agree⟩ := finite_grid D fin X Y f
  exact ⟨{
    extra := fun _ => .empty f S ∅
    rep := rep
    rr := reads
    mem := fun x => fin.mem_toFinset.mpr (mem x)
    agree := fun x d hd _ _ => agree x d (hF d hd) }⟩

section One
variable {A : Subgroup G} [A.Normal]

/-- **Proposition 10.** A locally finite kernel as in `Mild` has the two properties. No auxiliary
families are needed, and the size of the palette depends only on the number of moves. -/
theorem kernel_mild (h : Mild (QuotientGroup.mk' A)) : Kernel A where
  grid D sub fg := by
    obtain ⟨T,hT⟩ := Subgroup.isMulFG_iff.mp fg
    refine ⟨0,suffices_finite ?_⟩
    rw [← hT]
    refine h.1 _ T.finite_toSet fun a ha => ?_
    rw [QuotientGroup.ker_mk']
    exact sub (hT ▸ Subgroup.subset_closure ha)
  palette L S sym b c := by
    have ker : (QuotientGroup.mk' A).ker = A := QuotientGroup.ker_mk' A
    refine ⟨F (S.card+1),_,le_rfl,fun M hM => ?_⟩
    obtain ⟨E,hE,color⟩ := h.palette S sym M fun a ha =>
      ker.symm ▸ SolvableHyperfinite.Charts.band_le (hM a ha)
    exact ⟨E,fun a ha => ker ▸ hE a ha,color⟩

/-- **Proposition 7**, for a normal subgroup whose elements commute. -/
theorem kernel_abelian [Countable G] (comm : ∀ a ∈ A, ∀ b ∈ A, a*b = b*a) : Kernel A := by
  have : IsMulCommutative A := IsMulCommutative.of_comm fun u v => Subtype.ext
    (comm u.val u.property v.val v.property)
  infer_instance

end One

variable {N M : Subgroup G}

theorem kernel_congr {A B : Subgroup G} (h : A = B) (p : Kernel A) : Kernel B := h ▸ p

theorem kernel_factor {N' M' : Subgroup G} [N.Normal] [N'.Normal] (n : N = N') (m : M = M')
    (h : Kernel (M.map (QuotientGroup.mk' N))) : Kernel (M'.map (QuotientGroup.mk' N')) := by
  subst n m
  exact h

/-- The factor `S i/S (i+1)` of a chain that ends with `S n = 1` is tractable. The last factor may
be taken in `G` instead of `G/S n`. -/
def Passes (S : ℕ → Subgroup G) [∀ i, (S i).Normal] (n i : ℕ) : Prop :=
  Kernel ((S i).map (QuotientGroup.mk' (S (i+1)))) ∨ (i+1 = n ∧ Kernel (S i))

/-- A locally finite factor with finite conjugacy classes has a slow series with one step. -/
theorem mild_basic [N.Normal] [M.Normal] (loc : LocFin N M) (fc : FC N M) :
    Mild (QuotientGroup.mk' (M.map (QuotientGroup.mk' N))) := by
  let p := QuotientGroup.mk' N
  have ker : (QuotientGroup.mk' (M.map p)).ker = M.map p := QuotientGroup.ker_mk' _
  refine mild_fc ?_ ?_
  · intro S fin sub
    rw [ker] at sub
    choose! r hr using sub
    have e : p '' (r '' S) = S := by
      rw [Set.image_image]
      exact (Set.image_congr fun q hq => (hr hq).2).trans (Set.image_id' S)
    rw [← e]
    refine loc (r '' S) (fin.image r) ?_
    rintro _ ⟨q,hq,rfl⟩
    exact (hr hq).1
  · intro u hu
    rw [ker] at hu
    obtain ⟨a,ha,rfl⟩ := hu
    apply ((fc a ha).image (QuotientGroup.mk' ⊥)).subset
    rintro _ ⟨b,hb,rfl⟩
    rw [ker] at hb
    obtain ⟨c,hc,rfl⟩ := hb
    exact ⟨_,⟨c,hc,rfl⟩,by simp [p]⟩

/-- A factor that is abelian, or locally finite with finite conjugacy classes, is tractable. -/
theorem basic_kernel [Countable G] [N.Normal] [M.Normal] (h : Basic N M) :
    Kernel (M.map (QuotientGroup.mk' N)) := by
  have : Countable (G ⧸ N) := (QuotientGroup.mk'_surjective N).countable
  let p := QuotientGroup.mk' N
  rcases h with ab|⟨loc,fc⟩
  · refine kernel_abelian ?_
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    have := (QuotientGroup.eq_one_iff ⁅a,b⁆).mpr (ab a ha b hb)
    exact commutatorElement_eq_one_iff_mul_comm.mp ((map_commutatorElement p a b).symm.trans this)
  · exact kernel_mild (mild_basic loc fc)

/-- A last factor. -/
theorem basic_last [Countable G] [N.Normal] [M.Normal] (bot : N = ⊥) (h : Basic N M) :
    Kernel M ∧ ∀ a ∈ M, {b | ∃ g ∈ M, g*a*g⁻¹ = b}.Finite := by
  subst bot
  have inj : Function.Injective (QuotientGroup.mk' (⊥ : Subgroup G)) := by
    rw [← MonoidHom.ker_eq_bot_iff,QuotientGroup.ker_mk']
  rcases h with ab|⟨loc,fc⟩
  · have comm : ∀ a ∈ M, ∀ b ∈ M, a*b = b*a := fun a ha b hb =>
      commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp (ab a ha b hb))
    refine ⟨kernel_abelian comm,fun a ha => (Set.finite_singleton a).subset ?_⟩
    rintro _ ⟨g,hg,rfl⟩
    rw [comm g hg a ha,mul_inv_cancel_right]
    rfl
  · have ker : (QuotientGroup.mk' M).ker = M := QuotientGroup.ker_mk' M
    refine ⟨kernel_mild (mild_fc ?_ (by rw [ker]; exact fc)),fun a ha => ?_⟩
    · intro S fin sub
      rw [ker] at sub
      have k := loc S fin sub
      rw [← MonoidHom.map_closure,Subgroup.coe_map] at k
      exact k.of_finite_image inj.injOn
    · apply Set.Finite.of_finite_image (f := QuotientGroup.mk' (⊥ : Subgroup G)) _ inj.injOn
      apply (fc a ha).subset
      rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨g,hg,rfl⟩

end PolycyclicQuotients
