import Paper5.ShapeField
import Paper5.ExteriorTouch

/-!
# Controlling the support of a single change of marks (§14.3)

The old flow supplies the background of the prescription. Where a
mark is unchanged it already agrees with the given witness on every
incident edge. A one-step enlargement of the neighborhood where the
marks can differ therefore contains the entire change of flow.
-/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset

variable {G Z : Type} [Group G] {S : Finset G} {k : ℕ} {H : ℤ}
  {D : Proper S} {J : ℕ → Shape G} {F : ℕ → Space S k H} {n r : ℕ}
  {A B : Z → Set (Mark G)} {a : Z → G → SiteData G} {l : ℝ}

theorem Changed.spots (ch : Changed D A B r) (hr : Ready D J (H : ℝ) l n)
    (ha : ∀ z, Scattered D J (A z) n) (hb : ∀ z, Scattered D J (B z) n)
    {x : G} (hx : r + span J n < D.d 1 x) (z : Z) :
    spots J (B z) x = spots J (A z) x := by
  have far (p : Mark G) (hp : p.2 < n) (e : x ∈ hole J p.1 p.2) : r < D.d 1 p.1 := by
    have := near_hole hr hp e
    have := D.triangle 1 p.1 x
    omega
  ext p
  exact ⟨fun h => ⟨(ch z p (far p ((hb z).bounds p h.1) h.2)).mp h.1,h.2⟩,
    fun h => ⟨(ch z p (far p ((ha z).bounds p h.1) h.2)).mpr h.1,h.2⟩⟩

variable [TopologicalSpace Z] [MulAction G Z]

theorem prescribe_local (sym : ∀ s ∈ S, s⁻¹ ∈ S) (hr : Ready D J (H : ℝ) l (n+1))
    (ha : Family D J F n A a) (hb : ∀ z, Scattered D J (B z) (n+1))
    (cb : ∀ p, IsClopen {z | p ∈ B z}) (ch : Changed D A B r) :
    ∃ (g : Z → G → G → ℤ) (T : Finset G), Continuous g ∧ (∀ z, Valid S H (g z)) ∧
      (∀ z p, p ∈ B z → ∀ v ∈ (J p.2).B, ∀ s ∈ S, g z (p.1*v) s = ((F p.2).val v s).val) ∧
      (∀ z, ∀ x ∈ region J (B z), divAt S (g z) x = k) ∧
      (∀ z, ∀ x ∉ T, x ∈ reserved (a z) ↔ x ∈ region J (B z)) ∧
      ∀ z, ∀ x ∉ T, ∀ s ∈ S, g z x s = flow (a z) x s := by
  have cf : Continuous fun z => flow (a z) :=
    continuous_pi fun x => continuous_snd.comp ((continuous_apply x).comp ha.cont)
  have va := fun z => (ha.draws z).solves.valid
  obtain ⟨g,cg,vg,copy,out⟩ := prescribe hr hb cb F sym _ cf va
  have ha' (z) : Scattered D J (A z) (n+1) :=
    ⟨fun p hp => Nat.lt_succ_of_lt ((ha.placed z).bounds _ hp).2,(ha.placed z).far⟩
  let R := r + span J (n+1)
  let T := (D.finite 1 (R+1)).toFinset
  have far (x : G) (hx : x ∉ T) : R+1 < D.d 1 x :=
    Nat.lt_of_not_ge fun h => hx ((D.finite 1 (R+1)).mem_toFinset.mpr h)
  refine ⟨g,T,cg,vg,copy,?_,?_,?_⟩
  · rintro z x ⟨p,hp,e⟩
    obtain ⟨v,hv,rfl⟩ := (mem_hole J _ _ _).mp e
    exact (sum_congr rfl (copy z p hp v hv)).trans ((F p.2).property.2.2 v)
  · intro z x hx
    rw [(ha.draws z).region_eq]
    change (spots J (A z) x).Nonempty ↔ (spots J (B z) x).Nonempty
    rw [ch.spots hr ha' hb ((Nat.lt_succ_self R).trans (far x hx))]
  · intro z x hx s hs
    have e (p : Mark G) (hp : p ∈ B z) (hp' : p ∈ A z)
        (h : x ∈ hole J p.1 p.2 ∨ x*s ∈ hole J p.1 p.2) : g z x s = flow (a z) x s :=
      (touches sym vg copy hp hs h).trans
        (touches (P := A) (g := fun w => flow (a w)) sym va
          (fun w => (ha.draws w).copies) hp' hs h).symm
    by_cases h : x ∈ region J (B z)
    · obtain ⟨p,hp,h⟩ := h
      have mem : p ∈ spots J (A z) x := by
        rw [← ch.spots hr ha' hb ((Nat.lt_succ_self R).trans (far x hx))]
        exact ⟨hp,h⟩
      exact e p hp mem.1 (.inl h)
    by_cases h' : x*s ∈ region J (B z)
    · obtain ⟨p,hp,h'⟩ := h'
      have far' : R < D.d 1 (x*s) := by
        have := D.triangle 1 (x*s) x
        have hle := D.step x s hs
        rw [D.symm x] at hle
        have := far x hx
        omega
      have mem : p ∈ spots J (A z) (x*s) := by
        rw [← ch.spots hr ha' hb far']
        exact ⟨hp,h'⟩
      exact e p hp mem.1 (.inr h')
    exact out z x h s hs h'

end Paper5.Reduction.Shapes
