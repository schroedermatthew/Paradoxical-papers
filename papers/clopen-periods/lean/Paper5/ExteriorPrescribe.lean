import Paper5.ShapeRegion

/-!
# Prescribing the flow on the edges of every outer hole

For §§13.2 and 14.3 the same construction works with a zero background
or a previously constructed flow. Both endpoints are tested, so that
a prescription at one endpoint also fixes the reverse edge.
-/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset Filter Topology

variable {G Z : Type} [Group G] [TopologicalSpace Z] {S : Finset G}
  {k : ℕ} {H : ℤ} {D : Proper S} {J : ℕ → Shape G} {P : Z → Set (Mark G)}
  {C l : ℝ} {n : ℕ}

def spots (J : ℕ → Shape G) (A : Set (Mark G)) (x : G) : Set (Mark G) :=
  {p | p ∈ A ∧ x ∈ hole J p.1 p.2}

theorem spots_lc (hp : ∀ z, Scattered D J (P z) n)
    (cp : ∀ p, IsClopen {z | p ∈ P z}) (x : G) :
    IsLocallyConstant (fun z => spots J (P z) x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have h : ∀ᶠ w in 𝓝 z, ∀ i ∈ range n, ∀ v ∈ (J i).B,
      (x*v⁻¹,i) ∈ P w ↔ (x*v⁻¹,i) ∈ P z := by
    refine (eventually_all_finset _).mpr fun i _ =>
      (eventually_all_finset _).mpr fun v _ => ?_
    let p := (x*v⁻¹,i)
    by_cases e : p ∈ P z
    · filter_upwards [(cp p).isOpen.mem_nhds e] with w hw
      exact ⟨fun _ => e,fun _ => hw⟩
    filter_upwards [(cp p).isClosed.isOpen_compl.mem_nhds e] with w hw
    exact ⟨fun a => (hw a).elim,fun a => (e a).elim⟩
  filter_upwards [h] with w hw
  ext ⟨g,i⟩
  change (⟨g,i⟩ ∈ P w ∧ x ∈ hole J g i) ↔ (⟨g,i⟩ ∈ P z ∧ x ∈ hole J g i)
  by_cases a : x ∈ hole J g i
  · obtain ⟨v,hv,e⟩ := (mem_hole J g i x).mp a
    have eg : x*v⁻¹ = g := by rw [← e,mul_inv_cancel_right]
    by_cases hi : i < n
    · have eq := hw i (mem_range.mpr hi) v hv
      rw [eg] at eq
      exact and_congr eq Iff.rfl
    exact ⟨fun h => (hi ((hp w).bounds _ h.1)).elim,fun h => (hi ((hp z).bounds _ h.1)).elim⟩
  simp [a]

theorem clopen_region (hp : ∀ z, Scattered D J (P z) n)
    (cp : ∀ p, IsClopen {z | p ∈ P z}) (x : G) : IsClopen {z | x ∈ region J (P z)} := by
  refine ⟨isOpen_compl_iff.mp ?_,spots_lc hp cp x {s | s.Nonempty}⟩
  exact spots_lc hp cp x {s | ¬ s.Nonempty}

def prescribeAt (F : ℕ → Space S k H) (x s : G) (U V : Set (Mark G)) (b : ℤ) : ℤ :=
  if h : (U ∪ V).Nonempty then ((F h.choose.2).val (h.choose.1⁻¹*x) s).val else b

def prescribeFlow (J : ℕ → Shape G) (F : ℕ → Space S k H)
    (A : Set (Mark G)) (b : G → G → ℤ) (x s : G) :=
  prescribeAt F x s (spots J A x) (spots J A (x*s)) (b x s)

theorem continuous_prescribe (hp : ∀ z, Scattered D J (P z) n)
    (cp : ∀ p, IsClopen {z | p ∈ P z}) (F : ℕ → Space S k H)
    {b : Z → G → G → ℤ} (cb : Continuous b) :
    Continuous fun z => prescribeFlow J F (P z) (b z) := by
  refine continuous_pi fun x => continuous_pi fun s => ?_
  have h : IsLocallyConstant fun z => b z x s :=
    (IsLocallyConstant.iff_continuous _).mpr
      ((continuous_apply _).comp ((continuous_apply _).comp cb))
  exact ((spots_lc hp cp x).comp₂ ((spots_lc hp cp (x*s)).comp₂ h Prod.mk)
    fun U t => prescribeAt F x s U t.1 t.2).continuous

theorem prescribe (hr : Ready D J C l n) (hp : ∀ z, Scattered D J (P z) n)
    (cp : ∀ p, IsClopen {z | p ∈ P z}) (F : ℕ → Space S k H)
    (_sym : ∀ s ∈ S, s⁻¹ ∈ S) (b : Z → G → G → ℤ) (cb : Continuous b)
    (vb : ∀ z, Valid S H (b z)) :
    ∃ g : Z → G → G → ℤ, Continuous g ∧ (∀ z, Valid S H (g z)) ∧
      (∀ z p, p ∈ P z → ∀ v ∈ (J p.2).B, ∀ s ∈ S, g z (p.1*v) s = ((F p.2).val v s).val) ∧
      ∀ z x, x ∉ region J (P z) → ∀ s ∈ S, x*s ∉ region J (P z) → g z x s = b z x s := by
  refine ⟨_,continuous_prescribe hp cp F cb,?_,?_,?_⟩
  · intro z x s hs
    unfold prescribeFlow prescribeAt
    rw [mul_inv_cancel_right,Set.union_comm (spots J (P z) (x*s))]
    by_cases h : (spots J (P z) x ∪ spots J (P z) (x*s)).Nonempty
    · rw [dite_eq_left h,dite_eq_left h,← mul_assoc]
      exact ⟨abs_le.mpr (((F h.choose.2).val _ _).property),(F h.choose.2).property.2.1 _ _ hs⟩
    · rw [dite_eq_right h,dite_eq_right h]
      exact vb z x s hs
  · intro z p h v hv s hs
    have hx : p.1*v ∈ hole J p.1 p.2 := (mem_hole J _ _ _).mpr ⟨v,hv,rfl⟩
    have ne : (spots J (P z) (p.1*v) ∪ spots J (P z) (p.1*v*s)).Nonempty :=
      ⟨p,Or.inl ⟨h,hx⟩⟩
    have eq : ne.choose = p := by
      symm
      rcases ne.choose_spec with hq|hq
      · exact adjacent_same hr (hp z) h hq.1 hx hq.2 (by rw [D.self]; decide)
      · exact adjacent_same hr (hp z) h hq.1 hx hq.2 (D.step _ _ hs)
    unfold prescribeFlow prescribeAt
    rw [dite_eq_left ne,eq,inv_mul_cancel_left]
  · intro z x hx s _ hy
    have ne : ¬ (spots J (P z) x ∪ spots J (P z) (x*s)).Nonempty := by
      rintro ⟨p,h|h⟩
      · exact hx ⟨p,h⟩
      · exact hy ⟨p,h⟩
    exact dite_eq_right ne

end Paper5.Reduction.Shapes
