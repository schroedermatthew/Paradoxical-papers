import Paper7.LayerRecursionBase

/-! # Paper 7, §14.4. One step of the selection recursion

The Borel partition is formed at the current level after the compact
shift embedding. Every cyclic parent of the new representative lies
in the same cell. Saturation under the old prefix subgroup therefore
preserves the choice as well as the old compact layer.
-/

noncomputable section
open Function Set
namespace Paper7.Layer

variable {G I : Type} [Group G] {n : ℕ}

/-- Data retained at level k before applying the partition theorem
again. Eventual membership in every layer will encode the full history. -/
structure Stage (j : I → Cyclic n × G →* G) (good : List I → free G → Prop) where
  word : List I
  D : free G → free G
  cont : Continuous D
  inj : Injective D
  equiv : ∀ g : G, ∀ z, D (g • z) = lower j word g • D z
  valid : ∀ z, good word (D z)

variable {j : I → Cyclic n × G →* G} {selected : List I → free G → I}
    {good : List I → free G → Prop}

namespace Stage

def first (j : I → Cyclic n × G →* G) (bottom : ∀ x, good [] x) : Stage j good :=
  ⟨[],id,continuous_id,injective_id,fun _ _ => rfl,bottom⟩

variable [Countable G] (A : Stage j good)

/-- The actual compact layer, before taking the intersection. -/
def labels : Set (free G) :=
  ⋃ g ∈ H j A.word, (fun x => g • x) '' (A.D '' K G)

theorem mem_labels {x : free G} :
    x ∈ A.labels ↔ ∃ g ∈ H j A.word, ∃ z ∈ K G, g • A.D z = x := by
  simp [labels,Set.image_image]

theorem nonempty : A.labels.Nonempty := by
  obtain ⟨z,hz⟩ := nonempty_K G
  exact ⟨_,A.mem_labels.mpr ⟨1,(H j A.word).one_mem,z,hz,rfl⟩⟩

theorem compact [NeZero n] : IsCompact A.labels :=
  (H_finite j A.word).isCompact_biUnion fun g _ =>
    ((compact_K G).image A.cont).image (continuous_const_smul g)

theorem maps (g : G) (hg : g ∈ H j A.word) :
    MapsTo (g • ·) A.labels A.labels := by
  intro x hx
  obtain ⟨a,ha,z,hz,rfl⟩ := A.mem_labels.mp hx
  exact A.mem_labels.mpr ⟨g*a,(H j A.word).mul_mem hg ha,z,hz,mul_smul _ _ _⟩

theorem covered (stable : ClassInvariant j good) (x) (hx : x ∈ A.labels) : good A.word x := by
  obtain ⟨a,ha,z,_,rfl⟩ := A.mem_labels.mp hx
  rw [stable _ a ha]
  exact A.valid z

/-- Consecutive stages record both refinement and the choice of exit
from the earlier level throughout the later compact layer. -/
def Next (selected : List I → free G → I) (B : Stage j good) (i : I) :=
  B.word = A.word ++ [i] ∧ B.labels ⊆ A.labels ∧
    ∀ x ∈ B.labels, selected A.word x = i

theorem advance [MeasurableSpace I] [NeZero n]
    (marks : Partition j) (h : Choice j selected good) :
    ∃ B : Stage j good, ∃ i, A.Next selected B i := by
  let p := selected A.word ∘ A.D ∘ ψ
  have mp : Measurable p :=
    (h.measurable _).comp (A.cont.comp continuous_ψ).measurable
  obtain ⟨i,φ,hc,hi,he,cell⟩ := marks p mp
  obtain ⟨F,cf,if',eq,_,parents,_⟩ := select_factor (j i) φ hc hi he
    (fun z => selected A.word (A.D z) = i) cell
  have step (b : Cyclic n) (z : free G) :
      arm j A.word i b • A.D (F z) = A.D (j i (b,1) • F z) := (A.equiv _ _).symm
  let B : Stage j good := {
    word := A.word ++ [i]
    D := A.D ∘ F
    cont := A.cont.comp cf
    inj := A.inj.comp if'
    equiv := by
      intro g z
      simp only [comp_apply,eq,A.equiv,lower_snoc]
    valid := by
      intro z
      apply h.propagate
      intro b
      rw [comp_apply,step]
      exact ⟨(parents b z).2,A.valid _⟩ }
  refine ⟨B,i,rfl,?_⟩
  have all (x) (hx : x ∈ B.labels) : x ∈ A.labels ∧ selected A.word x = i := by
    obtain ⟨g,hg,z,_,rfl⟩ := B.mem_labels.mp hx
    obtain ⟨a,ha,b,rfl⟩ := (H_snoc j A.word i g).mp hg
    change (a * arm j A.word i b) • A.D (F z) ∈ A.labels ∧
      selected A.word ((a * arm j A.word i b) • A.D (F z)) = i
    rw [mul_smul,step,h.invariant _ a ha]
    exact ⟨A.mem_labels.mpr ⟨a,ha,_,(parents b z).1,rfl⟩,(parents b z).2⟩
  exact ⟨fun x hx => (all x hx).1,fun x hx => (all x hx).2⟩

end Stage
end Paper7.Layer
