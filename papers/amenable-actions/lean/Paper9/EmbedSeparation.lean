import Paper9.EmbedStage

/-! Count separating columns. A separating row determines a
unique separating column. It consumes a distinct nonzero column
of the preceding stage. Column zero is the output column. -/

open Filter Topology Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed.Stage
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {D E : Subgroup G} {b l k : ℕ}
  (s : Stage G X D b l) (t : Stage G X E k b)

theorem after {i : Fin b} {j u : Fin (l+1)} (le : j < u) {g : G}
    (hg : g ∈ s.a.A) (x : X) (e : ¬((s.row i j).active x ↔ (s.row i j).active (g • x))) :
    (s.row i u).active x ∧ (s.row i u).active (g • x) := by
  have stay (y : X) (a : (s.row i j).active y) : (s.row i u).active y := by
    simpa only [one_smul] using s.ramp i j u le 1 s.a.one y a
  by_cases a : (s.row i j).active x
  · exact ⟨stay x a,s.ramp i j u le g hg x a⟩
  have h : (s.row i j).active (g • x) :=
    Classical.byContradiction fun k => e (iff_of_false a k)
  exact ⟨by simpa only [inv_smul_smul] using s.ramp i j u le _ (s.a.inv g hg) _ h,stay _ h⟩

def loss (x y : X) : Finset (Fin (l+1)) := univ.filter fun j => s.sep j x y

theorem drops (ext : s.extendsStage t) {g : G} (hg : g ∈ t.a.A) (x : X) :
    (s.loss x (g • x)).card ≤ ((t.loss x (g • x)).erase 0).card := by
  let F := s.loss x (g • x)
  have a (j : ↥F) : s.sep j x (g • x) := (mem_filter.mp j.property).2
  choose f hf using a
  have inj : Function.Injective f := by
    intro j u h
    have e := hf j
    have d := hf u
    rw [← h] at d
    rcases lt_trichotomy j.val u.val with l|l|l
    · have c := s.after l (ext.1 hg) x e
      exact (d (iff_of_true c.1 c.2)).elim
    · exact Subtype.ext l
    have c := s.after l (ext.1 hg) x d
    exact (e (iff_of_true c.1 c.2)).elim
  let L := (t.loss x (g • x)).erase 0
  have mem (j : ↥F) : (f j).succ ∈ L :=
    mem_erase.mpr ⟨Fin.succ_ne_zero _,mem_filter.mpr
      ⟨mem_univ _,ext.2 g hg _ _ _ (hf j)⟩⟩
  let f' := fun j : ↥F => (⟨_,mem j⟩ : ↥L)
  have h : Function.Injective f' := fun j u e =>
    inj (Fin.succ_injective _ (congrArg Subtype.val e))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f' h

def final (x y : X) : Prop :=
  ∀ i, ((s.row i 0).active x ↔ (s.row i 0).active y) ∧
    ((s.row i 0).active x → (s.row i 0).E x y)

theorem equivalence : Equivalence s.final := by
  constructor
  · exact fun _ _ => ⟨Iff.rfl,fun h => h⟩
  · intro x y h i
    exact ⟨(h i).1.symm,fun hy => (s.row _ _).sym ((h i).2 ((h i).1.mpr hy))⟩
  intro x y z h e i
  exact ⟨(h i).1.trans (e i).1,fun hx =>
    (s.row _ _).trans ((h i).2 hx) ((e i).2 ((h i).1.mp hx))⟩

def moves : Finset G := univ.biUnion fun i => (s.row i 0).M

theorem bound (x y : X) (h : s.final x y) : ∃ g ∈ s.moves, g • x = y := by
  obtain ⟨i,hi⟩ := s.cover 0 x
  obtain ⟨g,hg,e⟩ := (s.row i 0).bound _ _ ((h i).2 hi)
  exact ⟨g,mem_biUnion.mpr ⟨_,mem_univ _,hg⟩,e⟩

theorem clopen [ContinuousConstSMul G X] (g : G) (hg : g ∈ s.moves) :
    IsClopen {x | s.final x (g • x)} := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hg
  have hd := (s.row i 0).sub g hi
  apply LC.clopen
  unfold final
  apply lc_all
  intro j x
  let r := s.row j 0
  filter_upwards [r.lc x,r.lc.comp (continuous_const_smul g) x,r.edge g hd x] with y a b c
  change (s.row j 0).active y = _ at a
  unfold r at a b c
  rw [a,b,c]

theorem output {g : G} (hg : g ∈ s.a.A) (x : X) (h : 0 ∉ s.loss x (g • x)) :
    s.final x (g • x) := by
  intro i
  have e : (s.row i 0).active x ↔ (s.row i 0).active (g • x) :=
    Classical.byContradiction fun he => h (mem_filter.mpr ⟨mem_univ _,i,he⟩)
  exact ⟨e,fun a => s.link i 0 g hg x a (e.mp a)⟩

end Paper9.Embed.Stage
