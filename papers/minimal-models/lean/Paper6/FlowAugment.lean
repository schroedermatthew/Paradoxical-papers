import Paper6.FlowReach

/-! # §§9.1–9.2. Finite changes and augmentation along a free path -/

noncomputable section
namespace Paper6.Flow.Network
open Classical Finset Relation

variable {V E : Type} (G : Network V E) (C k : ℤ) (P : Set V) (f : E → ℤ)

/-- (20) survives changing finitely many protected vertices and values.
Exclude also their neighbors to keep both endpoints of a crossing unchanged. -/
theorem crosses_change (hc : G.crosses C P f) {Q : Set V} {g : E → ℤ}
    (K : Finset V) (hp : ∀ x ∉ K, x ∈ P ↔ x ∈ Q) (hd : {e | f e ≠ g e}.Finite) :
    G.crosses C Q g := by
  intro v U hu hi hj T
  let R := K ∪ ((K.biUnion G.out).image G.dst ∪ hd.toFinset.image G.src)
  have hs : U \ (K : Set V) ⊆ G.exterior P v := by
    rintro x ⟨hx,hn⟩
    exact ⟨(hu hx).1,fun h => (hu hx).2 ((hp x hn).mp h)⟩
  have ht : (G.exterior P v \ (U \ (K : Set V))).Infinite := by
    refine (hj.sdiff K.finite_toSet).mono ?_
    rintro x ⟨⟨⟨hh,hout⟩,hn⟩,hk⟩
    exact ⟨⟨hh,fun h => hout ((hp x hk).mp h)⟩,fun h => hn h.1⟩
  obtain ⟨x,hx,hnot,y,hy,hx',hy',e,es,ed,lt⟩ :=
    hc v _ hs (hi.sdiff K.finite_toSet) ht (T ∪ R)
  have hR : x ∉ R := fun h => hnot (mem_union_right _ h)
  have hK : y ∉ K := by
    intro h
    exact hR (mem_union_right _ (mem_union_left _ (mem_image.mpr
      ⟨G.rev e,mem_biUnion.mpr ⟨y,h,(G.mem _ _).mpr ed⟩,(G.reverse e).trans es⟩)))
  have eq : f e = g e := by
    by_contra ne
    exact hR (mem_union_right _ (mem_union_right _ (mem_image.mpr
      ⟨e,hd.mem_toFinset.mpr ne,es⟩)))
  exact ⟨x,hx.1,fun h => hnot (mem_union_left _ h),y,fun h => hy ⟨h,hK⟩,
    (hu hx.1).2,fun h => hy' ((hp y hK).mpr h),e,es,ed,eq ▸ lt⟩

/-- Changes on a finite set of exterior edges. -/
def changes (g : E → ℤ) : Prop :=
  {e | f e ≠ g e}.Finite ∧ ∀ e, f e ≠ g e → G.src e ∉ P ∧ G.dst e ∉ P ∧ G.src e ≠ G.dst e

theorem changes_refl : G.changes P f f := by simp [changes]

theorem changes_trans {g q : E → ℤ} (h1 : G.changes P f g) (h2 : G.changes P g q) :
    G.changes P f q := by
  have split (e) (h : f e ≠ q e) : f e ≠ g e ∨ g e ≠ q e :=
    or_iff_not_imp_left.mpr fun n eq => h ((not_not.mp n).trans eq)
  exact ⟨(h1.1.union h2.1).subset (fun e he => split e he),
    fun e he => (split e he).elim (h1.2 e) (h2.2 e)⟩

/-- Add one unit along the traversal and subtract it on the reverse. -/
def push (e d : E) := f d + (if d = e then 1 else 0) - (if d = G.rev e then 1 else 0)

theorem push_support {e d : E} (h : f d ≠ G.push f e d) : d = e ∨ d = G.rev e := by
  by_contra! hn
  exact h (by simp [push,hn])

theorem push_changes {e : E} (hs : G.src e ∉ P) (ht : G.dst e ∉ P) (hne : G.src e ≠ G.dst e) :
    G.changes P f (G.push f e) := by
  constructor
  · exact ((Set.finite_singleton (G.rev e)).insert e).subset fun d h =>
      (G.push_support f h).elim (fun h => .inl h) (fun h => .inr h)
  intro d h
  rcases G.push_support f h with rfl | he
  · exact ⟨hs,ht,hne⟩
  rw [he,G.reverse]
  exact ⟨ht,hs,hne.symm⟩

theorem push_valid (hf : G.valid C f) {e : E} (h : f e < C) :
    G.valid C (G.push f e) := by
  intro d
  obtain ⟨hb,ha⟩ := hf d
  have a : G.rev d = e ↔ d = G.rev e := by
    exact ⟨fun h => (G.invol d).symm.trans (congrArg G.rev h),
      fun h => (congrArg G.rev h).trans (G.invol e)⟩
  have b : G.rev d = G.rev e ↔ d = e := G.invol.injective.eq_iff
  constructor
  · rw [abs_le] at hb ⊢
    have hn := (hf e).2
    unfold push
    split_ifs <;> grind
  · simp only [push,a,b,ha]
    ring

theorem push_effect (e : E) (x : V) :
    G.defect k (G.push f e) x = G.defect k f x - (if G.src e = x then 1 else 0) +
      (if G.dst e = x then 1 else 0) := by
  unfold defect divergence push dst
  rw [sum_sub_distrib,sum_add_distrib]
  simp [G.mem]
  ring

/-- A unit transfer from v to w, preserving capacity at every edge. -/
def transfer (v w : V) (g : E → ℤ) : Prop :=
  G.valid C g ∧ G.changes P f g ∧ ∀ x, G.defect k g x = G.defect k f x -
    (if v = x then 1 else 0) + (if w = x then 1 else 0)

/-- Shorten a path on revisiting an altered traversal. Its terminal
vertex already occurred, so the corresponding earlier transfer suffices. -/
theorem route (hf : G.valid C f) {v w : V} (h : ReflTransGen (G.free C P f) v w) :
    ∃ g, G.transfer C k P f v w g := by
  let R (T : Set V) := ∀ y ∈ T, ∃ g, G.transfer C k P f v y g ∧
    ∀ e, f e ≠ g e → G.dst e ∈ T
  suffices ∃ T, w ∈ T ∧ R T by
    obtain ⟨T,hw,hT⟩ := this
    exact (hT _ hw).imp fun _ hh => hh.1
  induction h with
  | refl =>
    refine ⟨{v},rfl,?_⟩
    rintro y (rfl : y = v)
    exact ⟨f,⟨hf,G.changes_refl P f,fun _ => by ring⟩,fun _ ne => (ne rfl).elim⟩
  | @tail x y _ step ih =>
    obtain ⟨T,hw,hT⟩ := ih
    obtain ⟨g,hg,past⟩ := hT _ hw
    obtain ⟨hx,hy,e,rfl,rfl,lt⟩ := step
    by_cases loop : G.src e = G.dst e
    · exact ⟨T,loop ▸ hw,hT⟩
    by_cases he : f e = g e
    · have ht : G.transfer C k P f v (G.dst e) (G.push g e) := by
        refine ⟨G.push_valid C g hg.1 (he ▸ lt),
          G.changes_trans P f hg.2.1 (G.push_changes P g hx hy loop),fun x => ?_⟩
        rw [G.push_effect,hg.2.2]
        ring
      refine ⟨insert (G.dst e) T,Set.mem_insert _ _,?_⟩
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | h
      · refine ⟨_,ht,fun d hd => ?_⟩
        by_cases ne : f d = g d
        · rcases G.push_support g (e := e) (show g d ≠ G.push g e d from ne ▸ hd) with rfl | eq
          · exact Set.mem_insert _ _
          · rw [eq,G.reverse]
            exact Set.mem_insert_of_mem _ hw
        exact Set.mem_insert_of_mem _ (past _ ne)
      obtain ⟨q,hq,hq'⟩ := hT _ h
      exact ⟨_,hq,fun d hd => Set.mem_insert_of_mem _ (hq' _ hd)⟩
    exact ⟨T,past _ he,hT⟩

end Paper6.Flow.Network
