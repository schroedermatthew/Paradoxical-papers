import Paper9.CutAssign
import Paper9.CutTile

/-! §2.2. A center has a finite list of incoming charts, one for each point of its fiber. Both this list and the used slots are locally constant. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} 

variable (p : Packing G A B (Fin (n+1)) (Fin n)) (T : Finset G) (r : X → G)
def labels (B : Set X) (T : Finset G) (r : X → G) (z : X) : Finset G :=
  T.filter fun g => g⁻¹ • z ∈ B ∧ r (g⁻¹ • z) = g

def slots (z : X) := (labels B T r z ×ˢ (Finset.univ : Finset (Fin (n+1)))).filter
  fun k => used p (k.1⁻¹ • z) k.2

omit [TopologicalSpace X] in
lemma label_mem (x : X) (hx : x ∈ B) (hr : ∀ x, r x ∈ T) :
    r x ∈ labels B T r (r x • x) :=
  Finset.mem_filter.mpr ⟨hr x,by rw [inv_smul_smul]; exact ⟨hx,rfl⟩⟩

lemma used_mem (x : X) (hx : x ∈ B) (hr : ∀ x, r x ∈ T)
    (i : Fin (n+1)) (h : used p x i) :
    (r x,i) ∈ slots p T r (r x • x) :=
  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨label_mem T r x hx hr,Finset.mem_univ _⟩,
    by simpa only [inv_smul_smul] using h⟩

lemma labels_lc [ContinuousConstSMul G X] (hb : IsClopen B) (lc : IsLocallyConstant r) :
    IsLocallyConstant (labels B T r) := by
  have l := vector (fun z : X => fun g : T => (g.val⁻¹ • z ∈ B ∧ r (g.val⁻¹ • z) = g.val))
    fun g => ((test hb).comp₂ lc (fun b a => b ∧ a = g.val)).comp_continuous (continuous_const_smul _)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  filter_upwards [l.eventually_eq z] with y h
  exact Finset.filter_congr fun g hg => Iff.of_eq (congrFun h ⟨g,hg⟩)

lemma slots_lc [ContinuousConstSMul G X] [CompactSpace X] (ha : IsClopen A) (hb : IsClopen B)
    (lc : IsLocallyConstant r) : IsLocallyConstant (slots p T r) := by
  have l := vector (fun z : X => fun g : T => used p (g.val⁻¹ • z))
    fun g => (used_lc ha p).comp_continuous (continuous_const_smul _)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  filter_upwards [l.eventually_eq z,(labels_lc T r hb lc).eventually_eq z] with y h e
  unfold slots
  rw [e]
  apply Finset.filter_congr
  intro k hk
  exact Iff.of_eq (congrFun (congrFun h ⟨k.1,(Finset.mem_filter.mp
    (Finset.mem_product.mp hk).1).1⟩) k.2)

lemma enough (hr : ∀ x, r x ∈ T) (z : X) (fill : Full p (fun y => some (r y)) z) :
    ∃ k, Works (labels B T r z) (slots p T r z) k := by
  apply layout
  · apply Finset.card_le_card_of_injOn (fun g => (g,Fin.last n))
    · intro g hg
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hg,Finset.mem_univ _⟩,
        fun h => last_unused p _ (Finset.mem_filter.mp h).2⟩
    exact fun _ _ _ _ h => congrArg Prod.fst h
  · obtain ⟨e,he⟩ := fill
    let V := labels B T r z ×ˢ Finset.univ \ slots p T r z
    have f (i) : e i ∈ V := by
      obtain ⟨h,hg,hu⟩ := he i
      have eq := Option.some.inj hg
      have ht : (e i).1 ∈ T := eq ▸ hr (pt e i z)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨ht,h,eq⟩,Finset.mem_univ _⟩,fun h' => hu (Finset.mem_filter.mp h').2⟩
    have l := Fintype.card_le_of_injective (fun i => (⟨_,f i⟩ : V))
      (fun _ _ h => e.injective (congrArg Subtype.val h))
    simpa only [Fintype.card_fin,Fintype.card_coe] using l
  exact Finset.filter_subset _ _

end Paper9.Cut
