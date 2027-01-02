import PolycyclicQuotients.Cells
import PolycyclicQuotients.Polycyclic
import SolvableProof.Descent

/-! # Common centers for all maps

Section 5.2. Let `G` act on a set, and let `f` map the set to a finite set. We look for finitely
many sets that cover the space, and for centers near the points of each set, such that `f` has the
same value at the centers of two points of one set that differ by a given move. Let `Q` be the
quotient of `Δ` by a tractable normal subgroup for which the numbers in (K1) are bounded. If `k`
sets are enough for `Q`, then a larger number of sets is enough for `Δ`. The kernel is used twice:
one grid gives names on `Q`, and a second one joins the corrections that (K2) leaves open. These
centers give charts that serve all pairs of subgroups. -/

noncomputable section
namespace PolycyclicQuotients
open scoped Classical Pointwise commutatorElement
open MetabelianHyperfinite PaletteWord LocalHirschHyperfinite.FiniteNeighborColoring
open SolvableHyperfinite (reads_const reads_id reads_pi reads_lift reads_shift)
open SolvableHyperfinite.Grid (Patch Rule)
open SolvableHyperfinite.Charts (Name Kernel Layout symmList in_symmList inv_symmList layout
  layer_ne band_le band_fg)

/-! ### Kernels with bounded numbers -/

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

/-! ### The property -/

/-- For every action of `G` and every map `f` into a finite set there are `k` sets that cover the
space, and for each of them a map to the finite set `R`, all computed from `f`. If two points of one
set differ by a move in `P`, then `f` has the same value at their centers. -/
def Centers (G : Type) [Group G] (k : ℕ) (P R : Finset G) : Prop :=
  ∀ (X : Type) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y),
    ∃ p : Fin k → Patch f P R, ∀ x, ∃ j, (p j).supp x

/-- For every finite set of moves `k` sets are enough. The finite set `R` is fixed before the action
and the coloring. -/
def Central (G : Type) [Group G] (k : ℕ) : Prop := ∀ P : Finset G, ∃ R, Centers G k P R

section Patches
variable {G X Y Z : Type} [Group G] [MulAction G X] {f : X → Y}

/-- A finite family of patches that cover the space can be indexed by `Fin k`. -/
theorem gather {ι : Type} [Fintype ι] {k : ℕ} (le : Fintype.card ι ≤ k) {P R : Finset G}
    (p : ι → Patch f P R) (cov : ∀ x, ∃ i, (p i).supp x) :
    ∃ q : Fin k → Patch f P R, ∀ x, ∃ j, (q j).supp x := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin k) by simpa using le)
  refine ⟨fun j => if h : ∃ i, e i = j then p h.choose else .empty f P R,fun x => ?_⟩
  obtain ⟨i,hi⟩ := cov x
  have h : ∃ i', e i' = e i := ⟨i,rfl⟩
  refine ⟨e i,?_⟩
  simp only [dite_eq_left h]
  rw [e.injective h.choose_spec]
  exact hi

/-- Let `p` be a patch for the coloring `F`, and let its moves contain all `t' * g * t⁻¹` with `g`
in `P` and `t`, `t'` in `T`. The points that `T` can move into the set of `p` form the set of a
patch for `f` with the moves `P`. -/
theorem spread [Countable G] {F : X → Z} (hF : SolvableHyperfinite.Reads G f F) {u : Z → Y}
    (hu : ∀ x, u (F x) = f x) {S N P T : Finset G} (p : Patch F S N)
    (hS : ∀ t ∈ T, ∀ t' ∈ T, ∀ g ∈ P, t'*g*t⁻¹ ∈ S) :
    ∃ q : Patch f P (N*T), ∀ x, q.supp x ↔ ∃ t ∈ T, p.supp (t • x) := by
  by_cases ne : Nonempty (N × T)
  · obtain ⟨q,hq⟩ := Patch.of_choices (f := f) (S := P) (L := N*T)
      (fun i : N × T => i.1.val*i.2.val) (fun i => Finset.mul_mem_mul i.1.property i.2.property)
      (fun x i => p.supp (i.2.val • x) ∧ p.rep (i.2.val • x) = i.1.val)
      (fun i => ((hF.trans (p.sr.move i.2.val)).prop
        ((hF.trans (p.rr.move i.2.val)).comp (· = i.1.val)) And)) (by
        rintro x g hg ⟨a,t⟩ ⟨a',t'⟩ ⟨hs,ha⟩ ⟨hs',ha'⟩
        have m : (t'.val*g*t.val⁻¹) • t.val • x = t'.val • g • x := by simp [mul_smul]
        have e := p.same (t.val • x) _ (hS _ t.property _ t'.property g hg) hs (by rwa [m])
        rw [m,ha,ha'] at e
        have e := congrArg u e
        rwa [hu,hu,← mul_smul,← mul_smul (a'.val)] at e)
    refine ⟨q,fun x => (hq x).trans ⟨?_,?_⟩⟩
    · rintro ⟨i,h,-⟩
      exact ⟨_,i.2.property,h⟩
    · rintro ⟨t,ht,h⟩
      exact ⟨(⟨_,p.inList _ h⟩,⟨t,ht⟩),h,rfl⟩
  · refine ⟨.empty f P _,fun x => ⟨fun h => h.elim,?_⟩⟩
    rintro ⟨t,ht,h⟩
    exact ne ⟨(⟨_,p.inList _ h⟩,⟨t,ht⟩)⟩

end Patches

/-! ### Finite groups -/

/-- For a finite group one set is enough, by Lemma 8. -/
theorem central_finite {G : Type} [Group G] [Finite G] : Central G 1 := by
  intro P
  let _ := Fintype.ofFinite G
  refine ⟨Finset.univ,fun X _ Y _ f => ?_⟩
  obtain ⟨r,rr,-,hr⟩ := finite_grid (⊤ : Subgroup G) (Set.toFinite _) X Y f
  exact ⟨fun _ => {
    supp := fun _ => True
    rep := r
    sr := reads_const _ _ _
    rr := rr
    inList := fun _ _ => Finset.mem_univ _
    same := fun x g _ _ _ => hr x g (Subgroup.mem_top g) },fun _ => ⟨0,trivial⟩⟩

/-! ### One kernel -/

/-- **Proposition 14.** Let the kernel of `π : Δ → Q` be tractable, and
let the numbers in (K1) be at most `b` for its finitely generated subgroups. If `k` sets are enough
for `Q`, then `k + 2 * b` sets are enough for `Δ`. -/
theorem Central.lift {Δ Q : Type} [Group Δ] [Group Q] [Countable Δ] {π : Δ →* Q}
    (sur : Function.Surjective π) {b k : ℕ} (ker : Bounded π.ker b) (h : Central Q k) :
    Central Δ (k+(b+b)) := by
  intro P
  have : Countable Q := sur.countable
  have := ker.kernel
  let L := ProperIntegerLength.ofCountable Δ
  -- the sets for names on `Q`
  obtain ⟨R,hR⟩ := h (P.image π)
  let B := symmList (R*(P.image π)*R⁻¹)
  have inv : ∀ s ∈ B, s⁻¹ ∈ B := inv_symmList _
  obtain ⟨p,cov⟩ := hR (Name Q (B.card+1)) (Fin (B.card+1)) Name.see
  obtain ⟨U,hU⟩ := reads_pi (u := fun (z : Name Q (B.card+1)) j => ((p j).supp z,(p j).rep z))
    fun j => (p j).sr.pair (p j).rr
  let C := (R ∪ U) ∪ (R ∪ U)*(P.image π)
  -- the first grid
  obtain ⟨W⟩ := layout sur L B C (P.sup L.len)
  obtain ⟨V,Y₁,hV,-,grid₁⟩ := Kernel.rule (A := π.ker) W.D band_le (band_fg _ _ _) (W.horiz ∅)
    (W.across P) fun g hg => (Finset.mem_filter.mp hg).2
  obtain ⟨M,hM,near⟩ := W.close_moves hV
  obtain ⟨E,hE,color⟩ := W.fits M hM
  -- the second grid
  let D := Subgroup.closure (↑E : Set Δ)
  have le : D ≤ π.ker := (Subgroup.closure_le _).mpr hE
  have fg : D.FG := Subgroup.isMulFG_iff.mpr ⟨E,rfl⟩
  let T := insert 1 E*(V*R.image W.σ)
  obtain ⟨V₂,Y₂,-,-,grid₂⟩ := Kernel.rule (A := π.ker) D le fg E (T*P*T⁻¹)
    fun g hg => Subgroup.subset_closure hg
  refine ⟨(V₂*(V*R.image W.σ) ∪ Y₁*W.liftSites) ∪ Y₂*T,fun X _ Y _ f => ?_⟩
  obtain ⟨g₂⟩ := grid₂ X Y f
  obtain ⟨O,hO⟩ := g₂.rr
  let O' := insert 1 (O ∪ V₂)
  obtain ⟨χ,rχ,hχ⟩ := color X Y f O'
  let F (x : X) : Fin W.p × (O' → Y) := (χ x,fun a => f (a.val • x))
  have rF : SolvableHyperfinite.Reads Δ f F := rχ.pair (reads_pi fun a => (reads_id Δ f).move a.val)
  obtain ⟨g₁⟩ := grid₁ X (Fin W.p × (O' → Y)) F
  -- names on `Q`
  let clear (x : X) : Prop := ∀ w ∈ W.U, ∀ i, ¬ (g₁.extra i).supp (W.σ w • x)
  let rep (x : X) (w : Q) : Δ := g₁.rep (W.σ w • x)*W.σ w
  let obs (x : X) (w : Q) := F (rep x w • x)
  let name (x : X) : Name Q (B.card+1) := ⟨layerNormalize B fun w => (obs x w).1⟩
  have agree {x : X} {g : Δ} {v : Q} (hx : clear x) (hy : clear (g • x)) (hg : g ∈ P)
      (hv : v ∈ W.U) (hw : v*π g ∈ W.U) : obs x (v*π g) = obs (g • x) v := by
    have r : (W.σ v*g*(W.σ (v*π g))⁻¹) • W.σ (v*π g) • x = W.σ v • g • x := by simp [mul_smul]
    have e := g₁.agree (W.σ (v*π g) • x) _
      (W.in_horiz hv hw rfl (Or.inr (Finset.le_sup (f := L.len) hg))) (hx _ hw)
    rw [r] at e
    simpa only [obs,rep,mul_smul] using e (hy _ hv)
  have shifted {x : X} {g : Δ} {v : Q} (hx : clear x) (hy : clear (g • x)) (hg : g ∈ P)
      (hv : v ∈ C) (hw : v*π g ∈ C) : name x (v*π g) = name (g • x) v := by
    refine layerNormalize_agree _ _ _ _ _ fun t ht => ?_
    have e := agree hx hy hg (Finset.mul_mem_mul ht hv)
      (by rw [mul_assoc]; exact Finset.mul_mem_mul ht hw)
    rw [mul_assoc] at e
    exact congrArg Prod.fst e
  -- everything is computed from `f`
  have rclear : SolvableHyperfinite.Reads Δ f clear := by
    have h := reads_pi (u := fun x (w : W.U) i => (g₁.extra i).supp (W.σ w.val • x)) fun w =>
      reads_pi fun i => rF.trans ((g₁.extra i).sr.move (W.σ w.val))
    refine reads_lift h fun x y e => propext ⟨fun a w hw i => ?_,fun a w hw i => ?_⟩
    · have := a w hw i
      rwa [show (g₁.extra i).supp (W.σ w • x) = (g₁.extra i).supp (W.σ w • y) from
        congrFun (congrFun e ⟨w,hw⟩) i] at this
    · have := a w hw i
      rwa [← show (g₁.extra i).supp (W.σ w • x) = (g₁.extra i).supp (W.σ w • y) from
        congrFun (congrFun e ⟨w,hw⟩) i] at this
  have rrep (w : Q) : SolvableHyperfinite.Reads Δ f fun x => g₁.rep (W.σ w • x) :=
    rF.trans (g₁.rr.move (W.σ w))
  have robs (w : Q) : SolvableHyperfinite.Reads Δ f fun x => obs x w := by
    let u (x : X) : V := ⟨g₁.rep (W.σ w • x),g₁.mem _⟩
    have h : SolvableHyperfinite.Reads Δ f u := reads_lift (rrep w) fun _ _ e => Subtype.ext e
    exact reads_shift (g := fun a : V => a.val*W.σ w) h rF
  have rname (w : Q) : SolvableHyperfinite.Reads Δ f fun x => name x w := by
    have h := reads_pi (u := fun x (a : ball B (localRadius B.card W.p)) => (obs x (a.val*w)).1)
      fun a => (robs _).comp Prod.fst
    exact reads_lift h fun x y e =>
      layerNormalize_agree B _ _ w w fun a ha => congrFun e ⟨a,ha⟩
  have rsite (j : Fin k) :
      SolvableHyperfinite.Reads Δ f fun x => ((p j).supp (name x),(p j).rep (name x)) := by
    have h := reads_pi (u := fun x (v : U) => name x v.val) fun v => rname _
    refine reads_lift h fun x y e => congrFun (hU (name x) (name y) fun v hv => ?_) j
    rw [Name.shift,Name.shift]
    exact congrFun e ⟨v,hv⟩
  -- the centers of the points in the sets for `Q`
  let good (x : X) (j : Fin k) (a : Δ) (w : Q) : Prop :=
    (clear x ∧ ((p j).supp (name x),(p j).rep (name x)) = (True,w)) ∧ g₁.rep (W.σ w • x) = a ∧
      ∀ t ∈ insert 1 E, ∀ i, ¬ (g₂.extra i).supp (t • (a*W.σ w) • x)
  have main (j : Fin k) : ∃ q : Patch f P (V₂*(V*R.image W.σ)), ∀ x, q.supp x ↔
      ∃ i : V₂ × V × R, good x j i.2.1.val i.2.2.val ∧
        g₂.rep ((i.2.1.val*W.σ i.2.2.val) • x) = i.1.val := by
    by_cases ne : Nonempty (V₂ × V × R)
    · refine Patch.of_choices (fun i : V₂ × V × R => i.1.val*(i.2.1.val*W.σ i.2.2.val))
        (fun i => Finset.mul_mem_mul i.1.property (Finset.mul_mem_mul i.2.1.property
          (Finset.mem_image_of_mem _ i.2.2.property))) _ (fun i => ?_) ?_
      · have h := reads_pi (u := fun x (t : ↥(insert 1 E)) i' =>
            (g₂.extra i').supp (t.val • (i.2.1.val*W.σ i.2.2.val) • x)) fun t =>
          reads_pi fun i' => by
            have := (g₂.extra i').sr.move (t.val*(i.2.1.val*W.σ i.2.2.val))
            simpa only [mul_smul] using this
        have h' : SolvableHyperfinite.Reads Δ f fun x => ∀ t ∈ insert 1 E, ∀ i',
            ¬ (g₂.extra i').supp (t • (i.2.1.val*W.σ i.2.2.val) • x) := by
          refine reads_lift h fun x y e => propext ⟨fun a t ht i' => ?_,fun a t ht i' => ?_⟩
          · have := a t ht i'
            rwa [show (g₂.extra i').supp _ = (g₂.extra i').supp _ from
              congrFun (congrFun e ⟨t,ht⟩) i'] at this
          · have := a t ht i'
            rwa [← show (g₂.extra i').supp _ = (g₂.extra i').supp _ from
              congrFun (congrFun e ⟨t,ht⟩) i'] at this
        exact ((rclear.prop ((rsite j).comp (· = (True,i.2.2.val))) And).prop
          (((rrep _).comp (· = i.2.1.val)).prop h' And) And).prop
            ((g₂.rr.move _).comp (· = i.1.val)) And
      rintro x g hg ⟨l,a,w⟩ ⟨l',a',w'⟩ ⟨⟨⟨hx,hw⟩,ha,ho⟩,hl⟩ ⟨⟨⟨hy,hw'⟩,ha',-⟩,hl'⟩
      obtain ⟨sx,ex⟩ := Prod.mk.inj hw
      obtain ⟨sy,ey⟩ := Prod.mk.inj hw'
      have πg : π g ∈ P.image π := Finset.mem_image_of_mem π hg
      have inC {v : Q} (hv : v ∈ R ∪ U) : v ∈ C := Finset.mem_union_left _ hv
      have inC' {v : Q} (hv : v ∈ R ∪ U) : v*π g ∈ C :=
        Finset.mem_union_right _ (Finset.mul_mem_mul hv πg)
      have wR : w.val ∈ R ∪ U := Finset.mem_union_left _ w.property
      have wR' : w'.val ∈ R ∪ U := Finset.mem_union_left _ w'.property
      -- the chart for `Q` joins `w` and `w' * π g`
      have same := congrFun (hU (π g • name x) (name (g • x)) fun v hv => by
        rw [Name.shift,Name.shift,Name.move]
        exact shifted hx hy hg (inC (Finset.mem_union_right _ hv))
          (inC' (Finset.mem_union_right _ hv))) j
      obtain ⟨s₁,s₂⟩ := Prod.mk.inj same
      have eq := (p j).same (name x) (π g) πg (of_eq_true sx) (by rw [s₁]; exact of_eq_true sy)
      rw [s₂,ex,ey,← mul_smul,Name.shift,Name.shift] at eq
      -- so these two sites have the same color
      let s := w'.val*π g*w.val⁻¹
      have hs : s ∈ B := in_symmList (Finset.mul_mem_mul (Finset.mul_mem_mul w'.property πg)
        (Finset.inv_mem_inv w.property))
      have sw : s*w.val = w'.val*π g := inv_mul_cancel_right _ _
      have cw : w.val ∈ W.U := W.mem_U (inC wR)
      have cs : s*w.val ∈ W.U := by rw [sw]; exact W.mem_U (inC' wR')
      have col : (obs x w.val).1 = (obs x (s*w.val)).1 := by
        by_contra hne
        refine layer_ne B inv (q := fun w => (obs x w).1) hs hne ?_
        rw [sw]
        exact eq
      -- the palette gives a correction `e`
      have mv := near s hs w.val cw cs _ (g₁.mem (W.σ w.val • x)) _ (g₁.mem (W.σ (s*w.val) • x))
      have go : (rep x (s*w.val)*(rep x w.val)⁻¹) • rep x w.val • x = rep x (s*w.val) • x := by
        simp [mul_smul]
      obtain ⟨e,he,win⟩ := hχ (rep x w.val • x) _ mv (by
        change χ _ = χ ((rep x (s*w.val)*(rep x w.val)⁻¹) • rep x w.val • x)
        rw [go]
        exact col)
      have obs' := congrArg Prod.snd (agree hx hy hg (W.mem_U (inC wR')) (W.mem_U (inC' wR')))
      have c₁ : rep x w.val = a.val*W.σ w.val := by simp only [rep,ha]
      have c₂ : rep (g • x) w'.val = a'.val*W.σ w'.val := by simp only [rep,ha']
      have win' : ∀ o ∈ O', f (o • (a'.val*W.σ w'.val) • g • x) =
          f (o • e • (a.val*W.σ w.val) • x) := by
        intro o ho'
        have h₁ := win o ho'
        have h₂ := congrFun obs' ⟨o,ho'⟩
        change f (o • (rep x (s*w.val)*(rep x w.val)⁻¹) • rep x w.val • x) = _ at h₁
        change f (o • rep x (w'.val*π g) • x) = f (o • rep (g • x) w'.val • g • x) at h₂
        rw [go,sw] at h₁
        rw [← c₁,← c₂,← h₂,h₁]
      -- the second grid joins the two centers
      have r₂ := hO _ _ fun o ho' => win' o (Finset.mem_insert_of_mem (Finset.mem_union_left _ ho'))
      have jn := g₂.agree ((a.val*W.σ w.val) • x) e he
        (fun i => by simpa only [one_smul] using ho 1 (Finset.mem_insert_self _ _) i)
        (fun i => ho e (Finset.mem_insert_of_mem he) i)
      have last := win' l'.val (Finset.mem_insert_of_mem (Finset.mem_union_right _ l'.property))
      change f ((l.val*(a.val*W.σ w.val)) • x) = f ((l'.val*(a'.val*W.σ w'.val)) • g • x)
      rw [mul_smul,mul_smul l'.val,last,← hl,← hl',jn,r₂]
    · refine ⟨.empty f P _,fun x => ⟨fun h => h.elim,?_⟩⟩
      rintro ⟨i,-⟩
      exact ne ⟨i⟩
  choose q₀ hq₀ using main
  -- the borders of the two grids
  choose q₁ hq₁ using fun i => spread rF (u := fun z => z.2 ⟨1,Finset.mem_insert_self _ _⟩)
    (fun x => by simp only [F,one_smul]) (P := P) (T := W.liftSites) (g₁.extra i) (by
      intro t ht t' ht' g hg
      exact Finset.mul_mem_mul (Finset.mul_mem_mul ht' hg) (Finset.inv_mem_inv ht))
  choose q₂ hq₂ using fun i => spread (reads_id Δ f) (u := id) (fun _ => rfl) (P := P) (T := T)
    (g₂.extra i) (by
      intro t ht t' ht' g hg
      exact Finset.mul_mem_mul (Finset.mul_mem_mul ht' hg) (Finset.inv_mem_inv ht))
  refine gather (ι := Fin k ⊕ (Fin (Kernel.size π.ker W.D) ⊕ Fin (Kernel.size π.ker D))) ?_
    (Sum.elim (fun j => (q₀ j).widen (Finset.subset_union_left.trans Finset.subset_union_left))
      (Sum.elim (fun i => (q₁ i).widen (Finset.subset_union_right.trans Finset.subset_union_left))
        fun i => (q₂ i).widen Finset.subset_union_right)) fun x => ?_
  · have a := ker.size W.D band_le (band_fg _ _ _)
    have b := ker.size D le fg
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  by_cases hx : clear x
  · obtain ⟨j,hj⟩ := cov (name x)
    have hw : (p j).rep (name x) ∈ R := (p j).inList _ hj
    have ha := g₁.mem (W.σ ((p j).rep (name x)) • x)
    by_cases ho : ∀ t ∈ insert 1 E, ∀ i,
        ¬ (g₂.extra i).supp (t • (g₁.rep (W.σ ((p j).rep (name x)) • x)*
          W.σ ((p j).rep (name x))) • x)
    · have hl := g₂.mem ((g₁.rep (W.σ ((p j).rep (name x)) • x)*W.σ ((p j).rep (name x))) • x)
      exact ⟨.inl j,(hq₀ j x).mpr ⟨(⟨_,hl⟩,⟨_,ha⟩,⟨_,hw⟩),
        ⟨⟨hx,Prod.ext (eq_true hj) rfl⟩,rfl,ho⟩,rfl⟩⟩
    · push Not at ho
      obtain ⟨t,ht,i,hi⟩ := ho
      refine ⟨.inr (.inr i),(hq₂ i x).mpr ⟨_,Finset.mul_mem_mul ht (Finset.mul_mem_mul ha
        (Finset.mem_image_of_mem _ hw)),?_⟩⟩
      rw [mul_smul]
      exact hi
  · simp only [clear] at hx
    push Not at hx
    obtain ⟨w,hw,i,hi⟩ := hx
    exact ⟨.inr (.inl i),(hq₁ i x).mpr ⟨_,Finset.mem_image_of_mem _ hw,hi⟩⟩

/-! ### Chains -/

/-- The property passes to isomorphic groups. -/
theorem Central.congr {A B : Type} [Group A] [Group B] [Countable A] (f : A →* B)
    (inj : Function.Injective f) (sur : Function.Surjective f) {k : ℕ} (h : Central B k) :
    Central A k :=
  h.lift sur (b := 0) (bounded_bot ((MonoidHom.ker_eq_bot_iff f).mpr inj))

/-- **Corollary 15**, for a chain of normal subgroups with a finite quotient `G/S 0` and with
tractable factors for which the numbers in (K1) are bounded. -/
theorem central_chain {G : Type} [Group G] [Countable G] (S : ℕ → Subgroup G) [∀ i, (S i).Normal]
    [Finite (G ⧸ S 0)] {n : ℕ} (bot : S n = ⊥) (down : ∀ i, S (i+1) ≤ S i) (b : ℕ → ℕ)
    (hb : ∀ i < n, Bounded ((S i).map (QuotientGroup.mk' (S (i+1)))) (b i)) :
    Central G (1+∑ i ∈ Finset.range n, (b i+b i)) := by
  have all (i : ℕ) (hi : i ≤ n) :
      Central (G ⧸ S i) (1+∑ l ∈ Finset.range i, (b l+b l)) := by
    induction i with
    | zero => exact central_finite
    | succ i ih =>
      have : Countable (G ⧸ S (i+1)) := (QuotientGroup.mk'_surjective (S (i+1))).countable
      rw [Finset.sum_range_succ,← Nat.add_assoc]
      exact (ih (by omega)).lift (projection_onto (down i))
        (by rw [projection_ker]; exact hb i (by omega))
  refine (all n le_rfl).congr (QuotientGroup.mk' (S n)) ?_ (QuotientGroup.mk'_surjective (S n))
  rw [← MonoidHom.ker_eq_bot_iff,QuotientGroup.ker_mk',bot]

/-- An abelian factor of rational rank at most `d` has the bound `(d + 1) * 2 ^ d`. -/
theorem bounded_factor {G : Type} [Group G] [Countable G] {N M : Subgroup G} [N.Normal] [M.Normal]
    (ab : ∀ a ∈ M, ∀ b ∈ M, ⁅a,b⁆ ∈ N) {d : ℕ} (rank : RankLE N M d) :
    Bounded (M.map (QuotientGroup.mk' N)) ((d+1)*2^d) := by
  let p := QuotientGroup.mk' N
  have : Countable (G ⧸ N) := (QuotientGroup.mk'_surjective N).countable
  refine bounded_abelian ?_ fun x hx => ?_
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    have := (QuotientGroup.eq_one_iff ⁅a,b⁆).mpr (ab a ha b hb)
    exact commutatorElement_eq_one_iff_mul_comm.mp ((map_commutatorElement p a b).symm.trans this)
  · choose y hy e using hx
    obtain ⟨m,ne,hm⟩ := rank y hy
    refine ⟨m,ne,Subgroup.mem_bot.mpr ?_⟩
    have := (map_powers p y m).symm.trans
      ((QuotientGroup.eq_one_iff _).mpr hm)
    rwa [show (fun j => p (y j) ^ m j) = fun j => x j ^ m j from funext fun j => by rw [e j]]
      at this

/-- A locally finite normal subgroup with a slow series has the bound `0`. -/
theorem bounded_mild {G : Type} [Group G] {A : Subgroup G} [A.Normal]
    (h : Mild (QuotientGroup.mk' A)) : Bounded A 0 where
  kernel := kernel_mild h
  size D sub fg := by
    obtain ⟨T,hT⟩ := Subgroup.isMulFG_iff.mp fg
    refine Kernel.size_le (suffices_finite ?_)
    rw [← hT]
    refine h.1 _ T.finite_toSet fun a ha => ?_
    rw [QuotientGroup.ker_mk']
    exact sub (hT ▸ Subgroup.subset_closure ha)

/-! ### Condition (a) -/

/-- The group has normal subgroups `S 0 ≥ S 1 ≥ ⋯ ≥ S n = 1` as in condition (a) of Theorem 2. The
quotient `G/S 0` is finite. Every factor `S i/S (i+1)` is abelian of finite rational rank, or it is
locally finite and has a slow series in `G/S (i+1)`. -/
def SeriesA (G : Type) [Group G] : Prop :=
  ∃ (n : ℕ) (S : ℕ → Subgroup G) (_ : ∀ i, (S i).Normal), Finite (G ⧸ S 0) ∧ S n = ⊥ ∧
    (∀ i, S (i+1) ≤ S i) ∧ ∀ i < n,
      ((∀ a ∈ S i, ∀ b ∈ S i, ⁅a,b⁆ ∈ S (i+1)) ∧ ∃ d, RankLE (S (i+1)) (S i) d) ∨
        Mild (QuotientGroup.mk' ((S i).map (QuotientGroup.mk' (S (i+1)))))

theorem SeriesA.central {G : Type} [Group G] [Countable G] (h : SeriesA G) : ∃ k, Central G k := by
  obtain ⟨n,S,_,_,bot,down,fac⟩ := h
  have ex (i : ℕ) : ∃ b, i < n → Bounded ((S i).map (QuotientGroup.mk' (S (i+1)))) b := by
    by_cases hi : i < n
    · rcases fac i hi with ⟨ab,d,rank⟩|m
      · exact ⟨_,fun _ => bounded_factor ab rank⟩
      · exact ⟨0,fun _ => bounded_mild m⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose b hb using ex
  exact ⟨_,central_chain S bot down b hb⟩

theorem FiniteHirsch.seriesA {G : Type} [Group G] (h : FiniteHirsch G) : SeriesA G := by
  obtain ⟨n,S,nm,d,fin,bot,down,fac⟩ := h
  exact ⟨n,S,nm,fin,bot,down,fun i hi => Or.inl ⟨(fac i hi).1,d i,(fac i hi).2⟩⟩

/-- **Condition (a)** of Theorem 2. -/
def LocalA (Q : Type) [Group Q] : Prop := ∀ H : Subgroup Q, Group.FG H → SeriesA H

theorem LocalHirsch.localA {Q : Type} [Group Q] (h : LocalHirsch Q) : LocalA Q :=
  fun H fg => (h H fg).seriesA

/-! ### Charts -/

/-- **Lemma 16.** If `k` sets are enough for the group `H`, then there is a chart in `H` with one
type and `k` indices for every finite set of moves. It serves all pairs of subgroups, and its only
test is `1`. -/
theorem Central.chart {J : Type} [Group J] {H : Subgroup J} {k : ℕ} (h : Central H k) (P : Finset J)
    (hP : ∀ g ∈ P, g ∈ H) :
    ∃ R, IsChart H (fun _ : Unit => k) (fun _ => P) (fun _ => R) Set.univ {1} := by
  obtain ⟨R,hR⟩ := h (P.subtype (· ∈ H))
  have c : IsChart (⊤ : Subgroup H) (fun _ : Unit => k) (fun _ => P.subtype (· ∈ H)) (fun _ => R)
      Set.univ {1} := by
    refine ⟨fun _ _ _ => Subgroup.mem_top _,fun _ _ _ => Subgroup.mem_top _,
      fun _ _ => Subgroup.mem_top _,Finset.mem_singleton_self 1,by simp,fun q _ => ?_⟩
    obtain ⟨p,cov⟩ := hR (Name H q) (Fin q) Name.see
    obtain ⟨W,hW⟩ := reads_pi (u := fun (z : Name H q) j => ((p j).supp z,(p j).rep z))
      fun j => (p j).sr.pair (p j).rr
    refine ⟨fun _ j => {z | (p j).supp z},fun _ j => (p j).rep,fun _ j z hz => (p j).inList z hz,
      ⟨fun z => ⟨(),cov z⟩,W,fun _ _ => Subgroup.mem_top _,fun y z e _ j => ?_⟩,
      fun _ _ _ z _ _ g hg j hz hy => ?_⟩
    · obtain ⟨a,b⟩ := Prod.mk.inj (congrFun (hW y z fun g hg => by
        simpa only [Name.shift] using e g hg) j)
      exact ⟨iff_of_eq a,fun _ => b⟩
    · simpa only [← mul_smul,Name.shift] using (p j).same z g hg hz hy
  have := c.extend H
  rw [show (P.subtype (· ∈ H)).map (Function.Embedding.subtype _) = P from
    Finset.subtype_map_of_mem hP,Finset.map_singleton] at this
  exact ⟨_,this.sub fun _ _ => Set.mem_univ _⟩

theorem Central.charts {J : Type} [Group J] {H : Subgroup J} {k : ℕ} (h : Central H k) :
    Charts H k Set.univ := fun P hP => (h.chart P hP).imp fun _ c => ⟨_,c⟩

/-- For every finitely generated subgroup some number of sets is enough. -/
def LocalCentral (Q : Type) [Group Q] : Prop :=
  ∀ H : Subgroup Q, Group.FG H → ∃ k, Central H k

theorem LocalCentral.comap {A B : Type} [Group A] [Countable A] [Group B] (f : A →* B)
    (inj : Function.Injective f) (h : LocalCentral B) : LocalCentral A := by
  intro H fg
  obtain ⟨k,hk⟩ := h (H.map f) (Group.fg_of_surjective (f.subgroupMap_surjective H))
  exact ⟨k,hk.congr (H.equivMapOfInjective f inj).toMonoidHom
    (H.equivMapOfInjective f inj).injective (H.equivMapOfInjective f inj).surjective⟩

theorem LocalCentral.congr {G : Type} [Group G] {N M : Subgroup G} [N.Normal] [M.Normal]
    (e : N = M) (h : LocalCentral (G ⧸ M)) : LocalCentral (G ⧸ N) := by
  subst e
  exact h

theorem LocalA.central {Q : Type} [Group Q] [Countable Q] (h : LocalA Q) : LocalCentral Q :=
  fun H fg => (h H fg).central

/-- **Theorem 12.** -/
theorem SeriesA.charts {J : Type} [Group J] [Countable J] {H : Subgroup J} (h : SeriesA H) :
    ∃ k, Charts H k Set.univ := h.central.imp fun _ c => c.charts

end PolycyclicQuotients
