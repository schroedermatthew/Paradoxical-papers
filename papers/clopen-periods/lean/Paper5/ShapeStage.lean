import Paper5.ShapeMarks
import Paper5.ReductionStages

/-! # The compact spaces of marked flows (§12.1) -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley TopologicalSpace Filter Topology

variable {G : Type} [Group G] {S : Finset G} {k : ℕ} {H : ℤ}
  (D : Proper S) (J : ℕ → Shape G) (F : ℕ → Space S k H)
  (n : ℕ)

abbrev Marks (G : Type) := ℕ → G → Bool

def markedAt (m : Marks G) (i : ℕ) : Set G := {g | m i g = true}

def Copies (f : Space S k H) (m : Marks G) :=
  ∀ i < n, ∀ g ∈ markedAt m i, ∀ v ∈ (J i).B, f.val (g*v) = (F i).val v

def admissible (z : Space S k H × Marks G) :=
  Marked D J (markedAt z.2) n ∧ Copies J F n z.1 z.2

theorem marked_closed :
    IsClosed {z : Space S k H × Marks G | admissible D J F n z} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  have fixed (i : ℕ) (g : G) :
      ∀ᶠ w : Space S k H × Marks G in 𝓝 z, g ∈ markedAt w.2 i ↔ g ∈ markedAt z.2 i := by
    have h : Continuous fun w : Space S k H × Marks G => w.2 i g :=
      (continuous_apply g).comp ((continuous_apply i).comp continuous_snd)
    filter_upwards [((isOpen_discrete ({z.2 i g} : Set Bool)).preimage h).mem_nhds
      (x := z) rfl] with w hw
    change w.2 i g = z.2 i g at hw
    simp [markedAt,hw]
  by_contra hn
  have recur (p : Space S k H × Marks G → Prop)
      (h : ∀ᶠ w in 𝓝 z, p w) : ∃ w, admissible D J F n w ∧ p w := by
    by_contra he
    apply hn
    filter_upwards [h] with w hw
    exact fun e => he ⟨w,e,hw⟩
  apply hz
  constructor
  · constructor
    · intro i hi g hg u j hj
      obtain ⟨w,hw,he,h'⟩ := recur _ ((fixed i g).and (fixed j (g*u)))
      exact h'.mp (hw.1.nested i hi _ (he.mpr hg) u j hj)
    · intro i j hij hj g hg h hh
      obtain ⟨w,hw,he,h'⟩ := recur _ ((fixed i g).and (fixed j h))
      exact hw.1.far i j hij hj _ (he.mpr hg) _ (h'.mpr hh)
    · intro i hi v
      obtain ⟨w,hw,he⟩ := recur _ ((Filter.eventually_all_finite
        (D.finite v (J i).R)).mpr (fun g _ => fixed i g))
      obtain ⟨g,hg,hv⟩ := hw.1.cover _ hi v
      exact ⟨g,(he g hv).mp hg,hv⟩
  · intro i hi g hg v hv
    funext t
    have h : Continuous fun w : Space S k H × Marks G => w.1.val (g*v) t :=
      (continuous_apply t).comp ((FlowSpace.continuous_at_vertex _).comp continuous_fst)
    have ht : ∀ᶠ w : Space S k H × Marks G in 𝓝 z, w.1.val (g*v) t = z.1.val (g*v) t :=
      ((isOpen_discrete ({z.1.val (g*v) t} : Set (Set.Icc (-H) H))).preimage h).mem_nhds (x := z) rfl
    obtain ⟨w,hw,he,h'⟩ := recur _ ((fixed i g).and ht)
    exact h'.symm.trans (congrFun (hw.2 i hi g (he.mpr hg) v hv) t)

def stage : Stage S k H where
  carrier := {f | ∃ m, admissible D J F n (f,m)}
  smul_mem' := by
    rintro a f ⟨m,hm,hf⟩
    let p : Marks G := fun i x => m i (a⁻¹*x)
    have mv (i g) : g ∈ markedAt p i ↔ a⁻¹*g ∈ markedAt m i := Iff.rfl
    have mul (j g v) (hv : v ∈ hole J g j) : a⁻¹*v ∈ hole J (a⁻¹*g) j := by
      obtain ⟨u,hu,rfl⟩ := (mem_hole J _ _ _).mp hv
      exact (mem_hole J _ _ _).mpr ⟨u,hu,mul_assoc _ _ _⟩
    refine ⟨p,⟨?_,?_,?_⟩,?_⟩
    · intro i hi g hg h j hj
      rw [mv,← mul_assoc]
      exact hm.nested i hi _ ((mv _ _).mp hg) h j hj
    · intro i j hij hj g hg h hh ne hn x hx y hy
      have he : (a⁻¹*g,i) ≠ (a⁻¹*h,j) := fun e =>
        ne (Prod.ext (mul_left_cancel (Prod.mk.inj e).1) (Prod.mk.inj e).2)
      rw [← D.left a⁻¹]
      apply hm.far i j hij hj _ ((mv _ _).mp hg) _ ((mv _ _).mp hh) he _
        _ (mul _ _ _ hx) _ (mul _ _ _ hy)
      simpa [mul_assoc] using hn
    · intro i hi v
      obtain ⟨g,hg,he⟩ := hm.cover i hi (a⁻¹*v)
      exact ⟨a*g,by rw [mv,inv_mul_cancel_left]; exact hg,
        by simpa using (D.left a (a⁻¹*v) g).trans_le he⟩
    · intro i hi g hg v hv
      change f.val (a⁻¹ * (g*v)) = _
      rw [← mul_assoc]
      exact hf i hi _ ((mv _ _).mp hg) v hv

theorem stage_closed : IsClosed (stage D J F n : Set (Space S k H)) := by
  have h : (stage D J F n : Set (Space S k H)) = Prod.fst '' {z | admissible D J F n z} :=
    Set.ext fun _ => ⟨fun ⟨m,e⟩ => ⟨(_,m),e,rfl⟩,by rintro ⟨⟨f,m⟩,h,rfl⟩; exact ⟨m,h⟩⟩
  rw [h]
  exact ((marked_closed D J F n).isCompact.image continuous_fst).isClosed

end Paper5.Reduction.Shapes
