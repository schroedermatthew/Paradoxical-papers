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

theorem kernel_trivial [Countable G] : Kernel (⊥ : Subgroup G) :=
  kernel_abelian fun a ha b hb => by rw [Subgroup.mem_bot.mp ha,Subgroup.mem_bot.mp hb]

end One

variable {N M : Subgroup G}

theorem kernel_congr {A B : Subgroup G} (h : A = B) (p : Kernel A) : Kernel B := h ▸ p

theorem kernel_factor {N' M' : Subgroup G} [N.Normal] [N'.Normal] (n : N = N') (m : M = M')
    (h : Kernel (M.map (QuotientGroup.mk' N))) : Kernel (M'.map (QuotientGroup.mk' N')) := by
  subst n m
  exact h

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

/-! ### Projections between quotients -/

section Projections
variable {N' : Subgroup G} [N.Normal] [N'.Normal] (le : N' ≤ N)

/-- The projection `G/N' → G/N`. -/
def projection : G ⧸ N' →* G ⧸ N := QuotientGroup.map N' N (MonoidHom.id G) le

theorem projection_comp :
    (projection le).comp (QuotientGroup.mk' N') = QuotientGroup.mk' N := MonoidHom.ext fun _ => rfl

theorem projection_onto : Function.Surjective (projection le) := by
  intro y
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N y
  exact ⟨QuotientGroup.mk' N' g,rfl⟩

theorem projection_ker : (projection le).ker = N.map (QuotientGroup.mk' N') := by
  ext q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N' q
  constructor
  · intro h
    exact ⟨g,(QuotientGroup.eq_one_iff g).mp h,rfl⟩
  · rintro ⟨a,ha,e⟩
    rw [← e]
    exact (QuotientGroup.eq_one_iff a).mpr ha

end Projections

/-! ### Isomorphic groups -/

section Isomorphisms
variable {G' : Type} [Group G'] (e : G ≃* G')

/-- The image of a subgroup under an isomorphism is tractable only if the subgroup is. -/
theorem kernel_iso {A : Subgroup G} (h : Kernel (A.map e.toMonoidHom)) : Kernel A := by
  have back {B : Subgroup G} {g : G'} (hg : g ∈ B.map e.toMonoidHom) : e.symm g ∈ B := by
    obtain ⟨b,hb,rfl⟩ := hg
    exact (e.symm_apply_apply b).symm ▸ hb
  have image {V : Finset G} {g : G} (hg : g ∈ V) : e g ∈ V.image e := Finset.mem_image_of_mem _ hg
  -- an action of `G` is an action of `G'`
  have act (X : Type) [MulAction G X] : ∃ _ : MulAction G' X, (∀ (g : G') (x : X),
      g • x = e.symm g • x) ∧ (∀ (g : G) (x : X), e g • x = g • x) ∧
      ∀ {Y Z : Type} {f : X → Y} {u : X → Z}, SolvableHyperfinite.Reads G' f u →
        SolvableHyperfinite.Reads G f u := by
    refine ⟨MulAction.compHom X e.symm.toMonoidHom,fun _ _ => rfl,fun g x => ?_,?_⟩
    · change e.symm (e g) • x = g • x
      rw [e.symm_apply_apply]
    · rintro Y Z f u ⟨V,hV⟩
      exact ⟨V.image e.symm,fun x y k => hV x y fun g hg => k _ (Finset.mem_image_of_mem _ hg)⟩
  refine ⟨fun D le fg => ?_,fun L S sym b c => ?_⟩
  · have : Group.FG D := (Group.fg_iff_subgroup_fg D).mpr fg
    obtain ⟨k,hk⟩ := h.grid (D.map e.toMonoidHom) (Subgroup.map_mono le)
      ((Group.fg_iff_subgroup_fg _).mp
        (Group.fg_of_surjective (e.toMonoidHom.subgroupMap_surjective D)))
    refine ⟨k,fun P S hP => ?_⟩
    obtain ⟨L₀,L₁,h₀,h₁,h⟩ := hk (P.image e) (S.image e) fun g hg => by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
      exact ⟨a,hP a ha,rfl⟩
    refine ⟨L₀.image e.symm,L₁.image e.symm,fun g hg => ?_,fun g hg => ?_,fun X _ Y _ f => ?_⟩
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
      exact back (h₀ a ha)
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
      exact back (h₁ a ha)
    obtain ⟨_,inv,act,read⟩ := act X
    obtain ⟨a⟩ := h X Y f
    refine ⟨⟨fun j => ⟨(a.extra j).supp,fun x => e.symm ((a.extra j).rep x),read (a.extra j).sr,
      (read (a.extra j).rr).comp e.symm,
      fun x hx => Finset.mem_image_of_mem _ ((a.extra j).inList x hx),fun x s hs hx hy => ?_⟩,
      fun x => e.symm (a.rep x),(read a.rr).comp e.symm,
      fun x => Finset.mem_image_of_mem _ (a.mem x),fun x d hd hx hy => ?_⟩⟩
    · have := (a.extra j).same x (e s) (image hs) hx (by rwa [act])
      rwa [act,inv,inv] at this
    · have := a.agree x (e d) (image hd) hx (by rwa [act])
      rwa [act,inv,inv] at this
  · let L' : MetabelianHyperfinite.ProperIntegerLength G' := {
      len := fun g => L.len (e.symm g)
      len_one := by rw [map_one,L.len_one]
      len_inv := fun g => by rw [map_inv,L.len_inv]
      len_mul := fun g h => by rw [map_mul]; exact L.len_mul _ _
      finite_ball := fun r => (L.finite_ball r).preimage e.symm.injective.injOn
      exponential_ball := by
        obtain ⟨C,hC,h⟩ := L.exponential_ball
        exact ⟨C,hC,fun r => (Set.encard_preimage_of_bijective e.symm.bijective _).le.trans (h r)⟩ }
    have len (g : G) : L'.len (e g) = L.len g := congrArg L.len (e.symm_apply_apply g)
    obtain ⟨p,r,hr,h⟩ := h.palette L' (S.image e) (fun s hs => by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      rw [← map_inv]
      exact image (sym a ha)) b c
    refine ⟨p,r,hr,fun M hM => ?_⟩
    obtain ⟨E,hE,color⟩ := h (M.image e) fun g hg => by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨n,w,hl,hw,rfl⟩ := hM a ha
      refine ⟨n,w.map e,by rwa [List.length_map],fun g hg => ?_,(map_list_prod e w).symm⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
      obtain ⟨m,l⟩ := (MetabelianHyperfinite.PaletteWord.mem_generators _ _ _ _).mp (hw b hb)
      exact (MetabelianHyperfinite.PaletteWord.mem_generators _ _ _ _).mpr
        ⟨⟨b,m,rfl⟩,(len b).trans_le l⟩
    refine ⟨E.image e.symm,fun g hg => ?_,fun X _ Y _ f W => ?_⟩
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
      exact back (hE a ha)
    obtain ⟨_,inv,act,read⟩ := act X
    obtain ⟨q,hq,k⟩ := color X Y f (W.image e)
    refine ⟨q,read hq,fun x g hg same => ?_⟩
    obtain ⟨d,hd,k⟩ := k x (e g) (by
      obtain ⟨t,ht,z,hz,rfl⟩ := Finset.mem_mul.mp hg
      obtain ⟨y,hy,s,hs,rfl⟩ := Finset.mem_mul.mp ht
      rw [map_mul,map_mul]
      exact Finset.mul_mem_mul (Finset.mul_mem_mul (image hy) (image hs)) (image hz))
      (by rwa [act])
    refine ⟨e.symm d,Finset.mem_image_of_mem _ hd,fun a ha => ?_⟩
    have := k (e a) (image ha)
    rwa [act,act,act,inv] at this

/-- If `φ : G → G'` is surjective with the kernel `N`, then the images of `A` in `G/N` and in `G'`
are tractable at the same time. -/
theorem kernel_image {φ : G →* G'} (sur : Function.Surjective φ) {N : Subgroup G} [N.Normal]
    (ker : φ.ker = N) {A : Subgroup G} :
    Kernel (A.map (QuotientGroup.mk' N)) ↔ Kernel (A.map φ) := by
  subst ker
  let e : G ⧸ φ.ker ≃* G' := QuotientGroup.quotientKerEquivOfSurjective φ sur
  have a : (A.map (QuotientGroup.mk' φ.ker)).map e.toMonoidHom = A.map φ := by
    rw [Subgroup.map_map]
    rfl
  refine ⟨fun h => kernel_iso e.symm ?_,fun h => kernel_iso e (a.symm ▸ h)⟩
  rw [← a,Subgroup.map_map]
  have : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun q => e.symm_apply_apply q
  rwa [this,Subgroup.map_id]

/-- The last factor of a chain, as a subgroup of `G`. -/
theorem kernel_last {N A : Subgroup G} [N.Normal] (bot : N = ⊥) :
    Kernel (A.map (QuotientGroup.mk' N)) ↔ Kernel A := by
  have := kernel_image (φ := MonoidHom.id G) Function.surjective_id (N := N)
    ((MonoidHom.ker_eq_bot_iff _).mpr Function.injective_id |>.trans bot.symm) (A := A)
  rwa [Subgroup.map_id] at this

end Isomorphisms

end PolycyclicQuotients
