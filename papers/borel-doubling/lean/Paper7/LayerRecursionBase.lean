import Paper7.LayerShift
import Paper7.LayerProbability

/-!
# Paper 7, §§14.3–14.4. Prefix subgroups and descendant copies

A word is stored in reading order, so advancing a layer appends one
letter on the right. At that step the new cyclic subgroup centralizes
the old prefix subgroup. The new descendants commute with both.
-/

noncomputable section
open Function Set
namespace Paper7.Layer

variable {G I : Type} [Group G] {n : ℕ}

/-- The subgroup generated so far and the map to the copy below it. -/
private structure Frame (G : Type) [Group G] where
  grp : Subgroup G
  down : G →* G
  central : ∀ a ∈ grp, ∀ g, Commute a (down g)

private def advance (A : Frame G) (j : Cyclic n × G →* G) : Frame G := by
  let r : Cyclic n →* G := A.down.comp (j.comp (MonoidHom.inl _ _))
  let d : G →* G := A.down.comp (j.comp (MonoidHom.inr _ _))
  let B : Subgroup G := {
    carrier := {x | ∃ a ∈ A.grp, ∃ b, x = a * r b}
    one_mem' := ⟨1,A.grp.one_mem,1,by simp⟩
    mul_mem' := by
      rintro _ _ ⟨a,ha,b,rfl⟩ ⟨c,hc,e,rfl⟩
      refine ⟨a*c,A.grp.mul_mem ha hc,b*e,?_⟩
      have eq : r b * c = c * r b := (A.central _ hc _).symm
      rw [map_mul,mul_assoc,← mul_assoc (r b),eq,mul_assoc,mul_assoc]
    inv_mem' := by
      rintro _ ⟨a,ha,b,rfl⟩
      refine ⟨a⁻¹,A.grp.inv_mem ha,b⁻¹,?_⟩
      rw [mul_inv_rev,← map_inv]
      exact (A.central _ (A.grp.inv_mem ha) _).symm }
  refine ⟨B,d,?_⟩
  rintro _ ⟨a,ha,b,rfl⟩ g
  have eq : Commute (b,(1 : G)) ((1 : Cyclic n),g) := by
    change (b,(1 : G)) * ((1 : Cyclic n),g) = ((1 : Cyclic n),g) * (b,(1 : G))
    simp
  exact (A.central _ ha _).mul_left ((eq.map j).map A.down)

variable (j : I → Cyclic n × G →* G)

private def frame (w : List I) : Frame G :=
  w.foldl (fun A i => advance A (j i))
    ⟨⊥,MonoidHom.id G,by
      intro a ha g
      rw [Subgroup.mem_bot.mp ha]
      exact Commute.one_left _⟩

def lower (w : List I) : G →* G := (frame j w).down
def H (w : List I) : Subgroup G := (frame j w).grp
def arm (w : List I) (i : I) : Cyclic n →* G :=
  (lower j w).comp ((j i).comp (MonoidHom.inl _ _))

@[simp] theorem lower_nil (g : G) : lower j [] g = g := rfl
@[simp] theorem H_nil : H j [] = ⊥ := rfl

theorem lower_snoc (w : List I) (i : I) (g : G) :
    lower j (w ++ [i]) g = lower j w (j i (1,g)) := by
  unfold lower frame
  rw [List.foldl_append]
  rfl

theorem arm_apply (w : List I) (i : I) (b : Cyclic n) :
    arm j w i b = lower j w (j i (b,1)) := rfl

theorem H_snoc (w : List I) (i : I) (g : G) :
    g ∈ H j (w ++ [i]) ↔ ∃ a ∈ H j w, ∃ b, g = a * arm j w i b := by
  unfold H frame
  rw [List.foldl_append]
  rfl

theorem H_central {w : List I} {a : G} (ha : a ∈ H j w) (g : G) :
    Commute a (lower j w g) := (frame j w).central _ ha g

theorem H_le (w : List I) (i : I) : H j w ≤ H j (w ++ [i]) := by
  intro a ha
  exact (H_snoc j w i _).mpr ⟨a,ha,1,by simp⟩

theorem arm_mem (w : List I) (i : I) (b : Cyclic n) : arm j w i b ∈ H j (w ++ [i]) :=
  (H_snoc j w i _).mpr ⟨1,(H j w).one_mem,b,by simp⟩

theorem H_finite [NeZero n] (w : List I) : (H j w : Set G).Finite := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w i ih =>
    apply (Set.Finite.image2 (fun a b => a * arm j w i b) ih (finite_univ (α := Cyclic n))).subset
    intro g hg
    obtain ⟨a,ha,b,rfl⟩ := (H_snoc j w i g).mp hg
    exact ⟨a,ha,b,mem_univ _,rfl⟩

/-- Marks's partition conclusion for the factor maps. -/
def Partition [MeasurableSpace I] : Prop :=
  ∀ p : free G → I, Measurable p →
    ∃ i : I, ∃ φ : free (Cyclic n × G) → free G,
      Continuous φ ∧ Injective φ ∧
        (∀ a : Cyclic n × G, ∀ z, φ (a • z) = j i a • φ z) ∧ ∀ z, p (φ z) = i

/-- The selector and the good-arrow predicate have the same value on
all representatives of a tagged vertex. -/
def ClassInvariant {T : Sort*} (P : List I → free G → T) : Prop :=
  ∀ w, ∀ g ∈ H j w, ∀ x, P w (g • x) = P w x

structure Choice [MeasurableSpace I] (selected : List I → free G → I)
    (good : List I → free G → Prop) : Prop where
  measurable : ∀ w, Measurable (selected w)
  invariant : ClassInvariant j selected
  stable : ClassInvariant j good
  bottom : ∀ x, good [] x
  propagate : ∀ w i x, (∀ b, selected w (arm j w i b • x) = i ∧
    good w (arm j w i b • x)) → good (w ++ [i]) x

end Paper7.Layer
