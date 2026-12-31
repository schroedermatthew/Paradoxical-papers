import Paper9.EmbedSelect
import Paper9.GermDefs

/-! Lemma 30(a), continuous lexicographic selection from tame classes. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.OrbitG

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

structure Selector (R : X → X → Prop) (s : X → X) : Prop where
  cont : Continuous s
  inside : ∀ x, R x (s x)
  same : ∀ {x y}, R x y → s x = s y

theorem lemma30a (R : Germ.Tame X) (d : Embed.Digits X) :
    ∃ s, Selector R.r s ∧ ∀ x y, R.r x y → ∀ n, d.code n (s x) ≤ d.code n y := by
  classical
  have pick (x : X) : ∃ y, R.r x y ∧ ∀ z, R.r x z → ∀ n, d.code n y ≤ d.code n z := by
    let K := (R.fin x).toFinset
    have mem (z) : z ∈ K ↔ R.r x z := (R.fin x).mem_toFinset
    obtain ⟨z,hz,min⟩ := d.least K ⟨x,(mem x).mpr (R.eqv.refl _)⟩
    exact ⟨z,(mem z).mp hz,fun w r => min _ ((mem w).mpr r)⟩
  choose s h min using pick
  have unique (x y) (r : R.r x y)
      (m : ∀ n, d.code n y ≤ d.code n (s x)) : y = s x :=
    d.sep _ _ fun n => le_antisymm (m n) (min x y r n)
  have same (x y) (r : R.r x y) : s x = s y :=
    unique y _ (R.eqv.trans (R.eqv.symm r) (h x)) (min x _ (R.eqv.trans r (h y)))
  have closed : IsClosed {p : X × X | s p.1 = p.2} := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    rintro ⟨x,y⟩ bad
    by_cases r : R.r x y
    · have hn : ¬ ∀ n, d.code n y ≤ d.code n (s x) := fun k => bad (unique _ _ r k).symm
      obtain ⟨n,k⟩ := not_forall.mp hn
      obtain ⟨f,e,move⟩ := R.move x (s x) (h x)
      have left := (d.lc n).comp (f.continuous.comp (continuous_fst : Continuous (@Prod.fst X X)))
      have right := (d.lc n).comp (continuous_snd : Continuous (@Prod.snd X X))
      filter_upwards [left (x,y),right (x,y)] with p ht hu
      intro eq
      apply k
      change s p.1 = p.2 at eq
      change d.code n (f p.1) = d.code n (f x) at ht
      change d.code n p.2 = d.code n y at hu
      rw [← hu,← e,← ht,← eq]
      exact min _ _ (move _) n
    · filter_upwards [R.closed.isOpen_compl.mem_nhds (show (x,y) ∈
        {p : X × X | R.r p.1 p.2}ᶜ from r)] with p hp
      intro eq
      change s p.1 = p.2 at eq
      exact hp (show R.r p.1 p.2 by rw [← eq]; exact h _)
  refine ⟨s,⟨?_,h,fun r => same _ _ r⟩,min⟩
  rw [continuous_iff_isClosed]
  intro U hu
  have eq : s ⁻¹' U = Prod.fst '' ({p : X × X | s p.1 = p.2} ∩ Prod.snd ⁻¹' U) := by
    ext x
    constructor
    · intro hx; exact ⟨(x,s x),⟨rfl,hx⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨e,hb⟩,ha⟩
      change a = x at ha; change s a = b at e
      subst x b
      exact hb
  rw [eq]
  exact ((closed.inter (hu.preimage continuous_snd)).isCompact.image continuous_fst).isClosed

end Paper9.OrbitG
