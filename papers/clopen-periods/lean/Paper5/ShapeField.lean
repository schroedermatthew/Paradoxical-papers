import Paper5.ShapeReplant
import Paper5.ReductionSeed
import Paper5.ExteriorPrescribe
import Paper5.ExteriorHistory

/-! # Parametrized, marked flows in the one-ended construction -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset Filter Topology

variable {G Z : Type} [Group G] {S : Finset G} {k : ℕ} {H : ℤ}
  (D : Proper S) (J : ℕ → Shape G) (F : ℕ → Space S k H)
  (n : ℕ) (P : Set (Mark G)) (u : G → SiteData G)

structure Draws : Prop where
  region_eq : reserved u = region J P
  solves : Solves S H k u
  copies : ∀ p ∈ P, ∀ v ∈ (J p.2).B, ∀ s ∈ S, flow u (p.1*v) s = ((F p.2).val v s).val

variable [TopologicalSpace Z] [MulAction G Z]

structure Family (A : Z → Set (Mark G)) (a : Z → G → SiteData G) : Prop where
  placed : ∀ z, Placed D J (A z) n 0
  cl : ∀ p, IsClopen {z | p ∈ A z}
  move : ∀ (g : G) z x i, (x,i) ∈ A (g • z) ↔ (g⁻¹*x,i) ∈ A z
  cont : Continuous a
  eqv : ∀ (g : G) z x, a (g • z) x = a z (g⁻¹*x)
  draws : ∀ z, Draws J F (A z) (a z)
  short : ∃ p, ∀ z, Short S H (reserved (a z)) (flow (a z)) (largest J n) p

variable {D J F n P u} {K : ℕ → Shape G} {L : ℕ → Space S k H}
  {A : Z → Set (Mark G)} {a : Z → G → SiteData G} {C l : ℝ}

theorem Family.transfer (h : Family D J F n A a)
    (e : ∀ i < n, K i = J i) (e' : ∀ i < n, L i = F i) :
    Family D K L n A a := by
  have eq (z i) : descendants K (A z) i = descendants J (A z) i := by
    ext x
    constructor <;> rintro ⟨p,hp,he⟩ <;> refine ⟨p,hp,?_⟩ <;>
      simpa only [branch,e _ ((h.placed z).bounds _ hp).2] using he
  have size : largest K n = largest J n := by
    unfold largest
    exact congrArg (max 1) (sup_congr rfl (fun i hi => by rw [e _ (mem_range.mp hi)]))
  refine ⟨?_,h.cl,h.move,h.cont,h.eqv,?_,by rw [size]; exact h.short⟩
  · intro z
    refine ⟨(h.placed z).bounds,?_,?_⟩
    · intro p hp q hq ne
      have i := ((h.placed z).bounds _ hp).2
      have j := ((h.placed z).bounds _ hq).2
      simpa only [Apart,hole,e _ i,e _ j,e _ ((min_le_left _ _).trans_lt i)]
        using (h.placed z).far _ hp _ hq ne
    · intro i le hi
      rw [eq,e _ hi]
      exact (h.placed z).cover _ le hi
  · intro z
    refine ⟨?_,(h.draws z).solves,?_⟩
    · rw [(h.draws z).region_eq]
      ext x
      constructor <;> rintro ⟨p,hp,he⟩ <;> refine ⟨p,hp,?_⟩ <;>
        simpa only [hole,e _ ((h.placed z).bounds _ hp).2] using he
    · intro p hp
      have i := ((h.placed z).bounds _ hp).2
      rw [e _ i,e' _ i]
      exact (h.draws z).copies p hp

/-- §14.3. Decode every mark, including those in inner lists. Each
coordinate sees only outer centers in a finite ball of radius span J n. -/
theorem Family.decode_marks (hr : Ready D J C l n) (ha : ∀ z, Placed D J (A z) n 0)
    (ca : ∀ p, IsClopen {z | p ∈ A z})
    (mv : ∀ (g : G) z x i, (x,i) ∈ A (g • z) ↔ (g⁻¹*x,i) ∈ A z) :
    ∃ m : C(Z,Marks G), (∀ z, markedAt (m z) = descendants J (A z)) ∧
      ∀ (g : G) z i v, m (g • z) i v = m z i (g⁻¹*v) := by
  let f : Z → Marks G := fun z i v => decide (v ∈ descendants J (A z) i)
  have c : Continuous f := by
    refine continuous_pi fun i => continuous_pi fun v => continuous_iff_continuousAt.mpr fun z => ?_
    have eh : ∀ᶠ t in 𝓝 z, f t i v = f z i v := by
      filter_upwards [near_eq D ca z v (span J n) n] with t ht
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨p,hp,hv⟩
        have h := ((ha t).bounds _ hp).2
        exact ⟨p,(ht p h (near_desc hr h hv)).mp hp,hv⟩
      · rintro ⟨p,hp,hv⟩
        have h := ((ha z).bounds _ hp).2
        exact ⟨p,(ht p h (near_desc hr h hv)).mpr hp,hv⟩
    exact tendsto_const_nhds.congr' (EventuallyEq.symm eh)
  refine ⟨⟨f,c⟩, by intro z; ext; simp [markedAt,f], ?_⟩
  intro g z i v
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨⟨x,j⟩,hp,hv⟩
    refine ⟨(g⁻¹*x,j),(mv g z x j).mp hp,?_⟩
    rcases branch_mem.mp hv with ⟨rfl,rfl⟩|⟨u,hu,rfl⟩
    · exact branch_mem.mpr (.inl ⟨rfl,rfl⟩)
    · exact branch_mem.mpr (.inr ⟨u,hu,mul_assoc _ _ _⟩)
  · rintro ⟨⟨x,j⟩,hp,hv⟩
    refine ⟨(g*x,j),(mv g z _ j).mpr (by simpa using hp),?_⟩
    rcases branch_mem.mp hv with ⟨e,rfl⟩|⟨u,hu,e⟩
    · exact branch_mem.mpr (.inl ⟨by simpa using (congrArg (g * ·) e),rfl⟩)
    · exact branch_mem.mpr (.inr ⟨u,hu,by simpa [mul_assoc] using congrArg (g * ·) e⟩)

/-- §14.3. The map to the marked flow space is continuous and equivariant
in the flow and in the entire family of marks. -/
theorem Family.to_marked_stage (h : Family D J F n A a) (hH : 0 ≤ H) (sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hr : Ready D J C l n) (hh : History D J F n) :
    ∃ p : C(Z,Space S k H × Marks G), (∀ z, admissible D J F n (p z)) ∧
      (∀ (g : G) z, (p (g • z)).1 = g • (p z).1) ∧
      ∀ (g : G) z i v, (p (g • z)).2 i v = (p z).2 i (g⁻¹*v) := by
  obtain ⟨m,me,mv⟩ := Family.decode_marks hr h.placed h.cl h.move
  let b : Z → G → G → ℤ := fun z x s => if s ∈ S then flow (a z) x s else 0
  have eq (z x s) (hs : s ∈ S) : b z x s = flow (a z) x s := ite_eq_left hs
  have hb (z x s) : b z x s ∈ Set.Icc (-H) H := by
    by_cases t : s ∈ S
    · rw [eq z x s t]
      exact abs_le.mp (((h.draws z).solves.valid x s t).1)
    · simp [b,t,hH]
  let f : Z → G → G → Set.Icc (-H) H := fun z x s => ⟨_,hb z x s⟩
  have cf : Continuous f := by
    refine continuous_pi fun x => continuous_pi fun s => Continuous.subtype_mk ?_ _
    by_cases t : s ∈ S
    · simp only [b,t,ite_true]
      exact (continuous_apply s).comp (continuous_snd.comp ((continuous_apply x).comp h.cont))
    · simpa only [b,t,ite_false] using (continuous_const (X := Z) (y := (0 : ℤ)))
  let f' : Z → Space S k H := fun z => ⟨f z,by
    refine ⟨fun x s t => ite_eq_right t,?_,?_⟩
    · intro x s t
      change b z _ _ = -b z _ _
      rw [eq _ _ _ (sym s t),eq _ _ _ t]
      exact ((h.draws z).solves.valid _ _ t).2
    · intro x
      exact (sum_congr rfl (eq z x)).trans ((h.draws z).solves.div x)⟩
  refine ⟨⟨fun z => (f' z,m z),(cf.subtype_mk _).prodMk m.continuous⟩,?_,?_,mv⟩
  · intro z
    apply (h.placed z).admissible hr hh (me z)
    intro p hp v hv
    funext s
    apply Subtype.ext
    change b z _ _ = _
    by_cases t : s ∈ S
    · exact (eq _ _ _ t).trans ((h.draws z).copies p hp v hv s t)
    · exact (ite_eq_right t).trans ((F p.2).property.1 v s t).symm
  intro g z
  apply Subtype.ext
  funext x s
  apply Subtype.ext
  change b (g • z) x s = b z (g⁻¹*x) s
  simp only [b,flow,h.eqv]

/-- Forget the marks after constructing the continuous marked map. -/
theorem Family.to_stage (h : Family D J F n A a) (hH : 0 ≤ H) (sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hr : Ready D J C l n) (hh : History D J F n) :
    ∃ q : C(Z,stage D J F n), ∀ (g : G) z, q (g • z) = g • q z := by
  obtain ⟨p,hp,mv,_⟩ := h.to_marked_stage hH sym hr hh
  refine ⟨⟨fun z => ⟨(p z).1,(p z).2,hp z⟩,(continuous_fst.comp p.continuous).subtype_mk _⟩,?_⟩
  exact fun g z => Subtype.ext (mv g z)

end Paper5.Reduction.Shapes
