import PolycyclicQuotients.Factors
import Mathlib.GroupTheory.Solvable

/-! # Finite chains of normal subgroups

`Mild` is the condition on a locally finite kernel in Theorem 2: it has a slow series. `refine` cuts
a factor with finite conjugacy classes into an abelian factor and a locally finite one. `solvable`
gives a chain for a solvable normal subgroup. -/

noncomputable section

namespace PolycyclicQuotients
open scoped Pointwise Classical
open FiniteSeries FiniteSeries.Paint
variable {G : Type} [Group G] {Q : Type} [Group Q]

/-- The kernel of `π` is locally finite, and it has a series of subgroups normal in `G` whose
successive factors satisfy the growth condition (1). -/
def Mild (π : G →* Q) : Prop := LocallyFinite π ∧
  ∃ (ι : Type) (_ : LinearOrder ι) (_ : OrderBot ι) (_ : OrderTop ι) (_ : WellFoundedLT ι)
    (L : ι → Subgroup G), Series π L ∧ ∀ i j, i ⋖ j → Slow (L i) (L j)

variable {π : G →* Q}

/-- **Lemma 9.** For such a kernel the number of colors depends only on the number of moves
in `T`. -/
theorem Mild.palette (h : Mild π) (T : Finset G) (sym : ∀ t ∈ T, t⁻¹ ∈ T) (M : Finset G)
    (hM : ∀ a ∈ M, a ∈ π.ker) :
    ∃ E : Finset G, (∀ e ∈ E, e ∈ π.ker) ∧
      ∀ (X : Type) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y) (V : Finset G),
        ∃ q : X → Fin (F (T.card+1)), Reads G f q ∧
          ∀ x : X, ∀ g ∈ M*T*M, q x = q (g • x) →
            ∃ e ∈ E, ∀ a ∈ V, f (a • g • x) = f (a • e • x) := by
  obtain ⟨loc,ι,_,_,_,_,L,s,slow⟩ := h
  exact _root_.PolycyclicQuotients.palette loc s slow T sym M hM

/-- A locally finite kernel with finite conjugacy classes has a series with one factor. -/
theorem mild_fc (loc : LocallyFinite π) (fc : FC ⊥ π.ker) : Mild π := by
  let L : Bool → Subgroup G := fun b => match b with
    | false => ⊥
    | true => π.ker
  have s : Series π L := {
    start := rfl
    finish := rfl
    mono := by
      intro a b h
      cases a <;> cases b
      · exact le_rfl
      · exact bot_le
      · exact absurd h (by decide)
      · exact le_rfl
    norm := by
      intro b
      cases b
      · exact inferInstanceAs (⊥ : Subgroup G).Normal
      · exact inferInstanceAs π.ker.Normal
    union := by
      intro i hi no
      cases i
      · exact absurd hi (lt_irrefl _)
      · exact (no ⟨false,by decide⟩).elim }
  refine ⟨loc,Bool,inferInstance,inferInstance,inferInstance,inferInstance,L,s,?_⟩
  intro i j h
  cases i <;> cases j
  · exact absurd h.1 (lt_irrefl _)
  · exact fc_slow (N := ⊥) (M := π.ker) loc le_rfl fc
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (lt_irrefl _)

end PolycyclicQuotients

namespace PolycyclicQuotients.Factors
open scoped Pointwise Classical commutatorElement
open FiniteSeries FiniteSeries.Paint

variable {G : Type} [Group G]

/-- Subgroups `M = S 0 ≥ S 1 ≥ ⋯ ≥ S n = ⊥`, all normal in `G`. -/
structure Chain (M : Subgroup G) (n : ℕ) where
  S : ℕ → Subgroup G
  top : S 0 = M
  bot : S n = ⊥
  down : ∀ i, S (i+1) ≤ S i
  normal : ∀ i, (S i).Normal

instance {M : Subgroup G} (n : ℕ) (C : Chain M n) (i : ℕ) : (C.S i).Normal := C.normal i

/-- Finite sets in `M` generate finite subgroups modulo `N`. -/
def LocFin (N M : Subgroup G) [N.Normal] : Prop :=
  ∀ S : Set G, S.Finite → S ⊆ M →
    (↑(Subgroup.closure (QuotientGroup.mk' N '' S)) : Set (G ⧸ N)).Finite

variable {N M : Subgroup G}

/-- The factor `M/N` is abelian, or it is locally finite with finite conjugacy classes. -/
def Basic (N M : Subgroup G) [N.Normal] : Prop :=
  (∀ a ∈ M, ∀ b ∈ M, ⁅a,b⁆ ∈ N) ∨ (LocFin N M ∧ FC N M)

theorem Basic.congr {N' M' : Subgroup G} [N.Normal] [N'.Normal] (n : N = N') (m : M = M')
    (h : Basic N M) : Basic N' M' := by
  subst n m
  exact h

/-- The same factor in a quotient `G/A`. -/
theorem Basic.quotient (A : Subgroup G) [A.Normal] [N.Normal] (h : Basic N M) :
    Basic (N.map (QuotientGroup.mk' A)) (M.map (QuotientGroup.mk' A)) := by
  let p := QuotientGroup.mk' A
  let r : G ⧸ N →* (G ⧸ A) ⧸ N.map p := QuotientGroup.lift N ((QuotientGroup.mk' (N.map p)).comp p)
    fun g hg => (QuotientGroup.eq_one_iff _).mpr ⟨g,hg,rfl⟩
  have er (g : G) : r (QuotientGroup.mk' N g) = QuotientGroup.mk' (N.map p) (p g) := rfl
  rcases h with ab|⟨loc,fc⟩
  · left
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨_,ab a ha b hb,map_commutatorElement p a b⟩
  refine Or.inr ⟨fun S fin sub => ?_,?_⟩
  · choose! t ht using sub
    have e : p '' (t '' S) = S := by
      rw [Set.image_image]
      exact (Set.image_congr fun q hq => (ht hq).2).trans (Set.image_id' S)
    have k := loc (t '' S) (fin.image t) (by rintro _ ⟨q,hq,rfl⟩; exact (ht hq).1)
    have im : r '' (QuotientGroup.mk' N '' (t '' S)) = QuotientGroup.mk' (N.map p) '' S := by
      conv_rhs => rw [← e,Set.image_image]
      rw [Set.image_image]
      rfl
    rw [← im,← MonoidHom.map_closure,Subgroup.coe_map]
    exact k.image _
  · rintro _ ⟨a,ha,rfl⟩
    apply ((fc a ha).image r).subset
    rintro _ ⟨_,⟨c,hc,rfl⟩,rfl⟩
    exact ⟨_,⟨c,hc,rfl⟩,by rw [er]; simp [p]⟩

/-- The subgroup between `N` and `M` which cuts the factor in two. -/
def cut (N M : Subgroup G) : Subgroup G := ⁅M,M⁆ ⊔ N

instance [N.Normal] [M.Normal] : (cut N M).Normal := by unfold cut; infer_instance

theorem cut_ge : N ≤ cut N M := le_sup_right

theorem cut_le [M.Normal] (h : N ≤ M) : cut N M ≤ M :=
  sup_le (Subgroup.commutator_le_left M M) h

theorem cut_comm {a b : G} (ha : a ∈ M) (hb : b ∈ M) : ⁅a,b⁆ ∈ cut N M :=
  (le_sup_left : ⁅M,M⁆ ≤ cut N M) (Subgroup.commutator_mem_commutator ha hb)

theorem cut_fc [N.Normal] [M.Normal] (h : N ≤ M) (fc : FC N M) : FC N (cut N M) := by
  intro u hu
  apply (fc u (cut_le h hu)).subset
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,cut_le h ha,rfl⟩

theorem cut_locFin [N.Normal] [M.Normal] (fc : FC N M) : LocFin N (cut N M) := by
  intro S fin sub
  let π := QuotientGroup.mk' N
  let H := M.map π
  have fcH : ∀ a ∈ H, {b | ∃ g ∈ H, g*a*g⁻¹ = b}.Finite := by
    rintro _ ⟨u,hu,rfl⟩
    apply (fc u hu).subset
    rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
    exact ⟨g,hg,by simp [π]⟩
  apply neumann H fcH _ (fin.image _)
  rintro _ ⟨g,hg,rfl⟩
  have k : (cut N M).map π ≤ ⁅H,H⁆ := by
    unfold cut
    rw [Subgroup.map_sup,Subgroup.map_commutator]
    apply sup_le le_rfl
    rintro _ ⟨g,hg,rfl⟩
    have e : π g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    rw [e]
    exact one_mem _
  exact k ⟨g,sub hg,rfl⟩

/-- **Lemma 11.** Each factor of a chain is replaced by two factors. If its conjugacy classes are
finite, then the first new factor is abelian, and the second is locally finite with finite
conjugacy classes. Otherwise the first new factor is trivial, and the second is the old one. -/
theorem refine {n : ℕ} (C : Chain M n) : ∃ D : Chain M (2*n), (∀ i, D.S (2*i) = C.S i) ∧
    ∀ i, (∀ a ∈ D.S (2*i), ∀ b ∈ D.S (2*i), ⁅a,b⁆ ∈ D.S (2*i+1)) ∧
      (FC (C.S (i+1)) (C.S i) → Basic (D.S (2*i+2)) (D.S (2*i+1))) ∧
      (¬ FC (C.S (i+1)) (C.S i) → D.S (2*i+1) = C.S i) := by
  let mid (i : ℕ) : Subgroup G :=
    if FC (C.S (i+1)) (C.S i) then cut (C.S (i+1)) (C.S i) else C.S i
  have mid_normal (i : ℕ) : (mid i).Normal := by
    simp only [mid]
    split <;> infer_instance
  have mid_le (i : ℕ) : mid i ≤ C.S i := by
    simp only [mid]
    split
    · exact cut_le (C.down i)
    · exact le_rfl
  have mid_ge (i : ℕ) : C.S (i+1) ≤ mid i := by
    simp only [mid]
    split
    · exact cut_ge
    · exact C.down i
  let T (k : ℕ) : Subgroup G := if k % 2 = 0 then C.S (k/2) else mid (k/2)
  have ev (i : ℕ) : T (2*i) = C.S i := by simp [T]
  have od (i : ℕ) : T (2*i+1) = mid i := by
    have e : (2*i+1)/2 = i := by omega
    simp [T,e]
  have nm (k : ℕ) : (T k).Normal := by
    rcases Nat.even_or_odd' k with ⟨i,rfl|rfl⟩
    · rw [ev]; exact C.normal i
    · rw [od]; exact mid_normal i
  let D : Chain M (2*n) := {
    S := T
    top := by rw [show T 0 = C.S 0 from ev 0]; exact C.top
    bot := by rw [ev]; exact C.bot
    down := by
      intro k
      rcases Nat.even_or_odd' k with ⟨i,rfl|rfl⟩
      · rw [od,ev]; exact mid_le i
      · rw [show 2*i+1+1 = 2*(i+1) by ring,ev,od]; exact mid_ge i
    normal := nm }
  refine ⟨D,ev,fun i => ⟨?_,fun fc => ?_,fun no => ?_⟩⟩
  · intro a ha b hb
    have ha : a ∈ C.S i := ev i ▸ ha
    have hb : b ∈ C.S i := ev i ▸ hb
    change ⁅a,b⁆ ∈ T (2*i+1)
    rw [od]
    simp only [mid]
    split
    · exact cut_comm ha hb
    · exact Subgroup.commutator_le_left _ _ (Subgroup.commutator_mem_commutator ha hb)
  · have e : mid i = cut (C.S (i+1)) (C.S i) := ite_eq_left fc
    exact Basic.congr (ev (i+1)).symm (e.symm.trans (od i).symm)
      (Or.inr ⟨cut_locFin fc,cut_fc (C.down i) fc⟩)
  · exact (od i).trans (ite_eq_right no)

/-- The derived series of a normal subgroup, inside the whole group. -/
def der (M : Subgroup G) : ℕ → Subgroup G
  | 0 => M
  | i+1 => ⁅der M i,der M i⁆

theorem der_normal [M.Normal] (i : ℕ) : (der M i).Normal := by
  induction i with
  | zero => assumption
  | succ i ih => exact Subgroup.commutator_normal _ _

theorem der_map (i : ℕ) : (Subgroup.derivedSeries M i).map M.subtype = der M i := by
  induction i with
  | zero =>
    rw [Subgroup.derivedSeries_zero,← MonoidHom.range_eq_map,Subgroup.range_subtype]
    rfl
  | succ i ih => rw [Subgroup.derivedSeries_succ,Subgroup.map_commutator,ih,der]

/-- A solvable normal subgroup has a finite chain with abelian factors. -/
theorem solvable [M.Normal] (h : Group.IsSolvable M) : ∃ n, ∃ C : Chain M n,
    ∀ i, ∀ a ∈ C.S i, ∀ b ∈ C.S i, ⁅a,b⁆ ∈ C.S (i+1) := by
  obtain ⟨n,hn⟩ := h.solvable
  exact ⟨n,{
    S := der M
    top := rfl
    bot := by rw [← der_map,hn,Subgroup.map_bot]
    down := fun i => by
      have := der_normal (M := M) i
      exact Subgroup.commutator_le_left _ _
    normal := der_normal },fun i a ha b hb => Subgroup.commutator_mem_commutator ha hb⟩

end PolycyclicQuotients.Factors
