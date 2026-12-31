import Paper5.GroveLinks
import Paper5.GroveSlide

/-! # Continuous removal at a prospective leaf

A vertex need not be a leaf for all base points. Attempt a slide
whenever any edge leaves the finite set. A leaf always permits it.
-/
noncomputable section
namespace Paper5.Grove.Family
open Classical Filter Topology Finset

variable {Γ X ι : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X ι) (T E : Finset (V Γ ι)) (v : V Γ ι)
local notation "W" => V Γ ι

def exits (x : X) : Set W := {i | F.adj x v i ∧ i ∉ E}

def pick (s : Set W) (v : W) := if h : s.Nonempty then h.choose else v

def way (x : X) := pick (F.exits E v x) v

def Leaf (x : X) := ∀ a b, a ∈ E → b ∈ E → F.adj x v a → F.adj x v b → a = b

theorem way_ok (x : X) (h : F.Leaf E v x) (hv : F.active x v) :
    F.way E v x ∈ F.exits E v x := by
  have ex : (F.exits E v x).Nonempty := by
    obtain ⟨w,hw⟩ := hv
    obtain ⟨a,b,ha,hb,ne⟩ := F.enough (Or.inl hw)
    by_cases e : a ∈ E
    · exact ⟨b,.inl hb,fun t => ne (h _ _ e t (.inl ha) (.inl hb))⟩
    exact ⟨a,.inl ha,e⟩
  rw [way,pick,dite_eq_left ex]
  exact ex.choose_spec

def atLeaf (z : F.Stopped) : F.Stopped :=
  if h : v ∈ F.stops z ∧ v ∉ T ∧ F.way E v z.val.1 ∈ F.exits E v z.val.1 then
    F.slide h.1 h.2.2.1 else z

theorem leaf_base (z : F.Stopped) : (F.atLeaf T E v z).val.1 = z.val.1 := by
  unfold atLeaf
  split <;> rfl

theorem leaf_stops (z : F.Stopped) (h : F.Leaf E v z.val.1) :
    F.stops (F.atLeaf T E v z) ∩ (E : Set W) ⊆ F.stops z ∩ {u | u ≠ v ∨ v ∈ T} := by
  unfold atLeaf
  split
  · rename_i e
    rw [F.slide_stops]
    rintro w ⟨rfl | ⟨a,b⟩,hw⟩
    · exact (e.2.2.2 hw).elim
    exact ⟨a,.inl b⟩
  · rename_i e
    rintro w ⟨hw,_⟩
    refine ⟨hw,?_⟩
    by_cases ne : w = v
    · subst w
      exact .inr (by_contra fun no => e ⟨hw,no,F.way_ok E v _ h hw.1⟩)
    exact .inl ne

theorem leaf_keep (z : F.Stopped) (sub : (T : Set W) ⊆ F.stops z) :
    (T : Set W) ⊆ F.stops (F.atLeaf T E v z) := by
  unfold atLeaf
  split
  · rename_i e
    rw [F.slide_stops]
    intro w hw
    exact .inr ⟨sub hw,fun t => e.2.1 ((show w = v from t) ▸ hw)⟩
  · exact sub

theorem exits_lc (x : X) : ∀ᶠ y in 𝓝 x, F.exits E v y = F.exits E v x := by
  have h (w : W) : ∀ᶠ y in 𝓝 x, F.adj y v w ↔ F.adj x v w := by
    by_cases e : F.adj x v w
    · filter_upwards [(F.cl_adj v w).isOpen.mem_nhds e] with y hy using iff_of_true hy e
    · filter_upwards [(F.cl_adj v w).isClosed.isOpen_compl.mem_nhds e] with y hy using iff_of_false hy e
  filter_upwards [(eventually_all_finset (F.nbr v)).mpr (fun w _ => h w)] with y hy
  exact Set.ext fun w => and_congr
    (⟨fun e => (hy w (F.bound e)).mp e,fun e => (hy w (F.bound e)).mpr e⟩ : F.adj y v w ↔ F.adj x v w)
    Iff.rfl

theorem leaf_cont : Continuous (F.atLeaf T E v) := by
  apply Continuous.subtype_mk (f := fun z : F.Stopped => (F.atLeaf T E v z).val)
  apply Continuous.prodMk
  · simp_rw [F.leaf_base T E v]
    exact F.stopProj.continuous
  apply continuous_pi
  intro u
  apply (IsLocallyConstant.iff_continuous _).mp
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have test : ∀ᶠ w in 𝓝 z, v ∈ F.stops w ↔ v ∈ F.stops z := by
    by_cases e : v ∈ F.stops z
    · filter_upwards [(F.stop_clopen v).isOpen.mem_nhds e] with w hw using iff_of_true hw e
    · filter_upwards [(F.stop_clopen v).isClosed.isOpen_compl.mem_nhds e] with w hw using iff_of_false hw e
  filter_upwards [test,(F.cl_label u (z.val.2 u)).isOpen.mem_nhds (x := z) rfl,
    F.stopProj.continuous.continuousAt.eventually (F.exits_lc E v z.val.1)] with w t hu he
  change F.exits E v w.val.1 = _ at he
  change w.val.2 u = z.val.2 u at hu
  have b : F.way E v w.val.1 = F.way E v z.val.1 := by rw [way,way,he]
  have c : F.way E v w.val.1 ∈ F.exits E v w.val.1 ↔ F.way E v z.val.1 ∈ F.exits E v z.val.1 := by
    rw [b,he]
  unfold atLeaf
  split <;> split
  · simp only [slide,flipped,b,hu]
  · tauto
  · tauto
  · exact hu

theorem leaf_fixed (z : F.Stopped) (u : W)
    (e : F.Linked z.val.1 u v → v ∈ F.stops z → v ∈ T) :
    (F.atLeaf T E v z).val.2 u = z.val.2 u := by
  unfold atLeaf
  split
  · rename_i a
    have no : ¬ F.Linked z.val.1 u v := fun t => a.2.1 (e t a.1)
    have ne : u ≠ v := fun t => no (t ▸ Linked.self)
    have ne' : u ≠ F.way E v z.val.1 := by
      intro b
      subst u
      exact no ((Linked.self.edge a.2.2.1).symm)
    simp only [slide,flipped,ite_eq_right ne,ite_eq_right ne']
  · rfl

theorem leaf_reads (z w : F.Stopped) (u : W) (e : z.val.1 = w.val.1)
    (a : ∀ t, F.Linked z.val.1 u t → z.val.2 t = w.val.2 t) :
    (F.atLeaf T E v z).val.2 u = (F.atLeaf T E v w).val.2 u := by
  by_cases b : F.Linked z.val.1 u v
  · have t : v ∈ F.stops z ↔ v ∈ F.stops w := by simp [stops,e,a v b]
    have hu := a _ .self
    unfold atLeaf
    split <;> split
    · simp only [slide,flipped,e,hu]
    · grind
    · grind
    · exact hu
  rw [F.leaf_fixed T E v z _ (fun c => (b c).elim),
    F.leaf_fixed T E v w _ (fun c => (b (e.symm ▸ c)).elim)]
  exact a _ .self

end Paper5.Grove.Family
