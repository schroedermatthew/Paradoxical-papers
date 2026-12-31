import Paper9.CutVacant
import Paper9.CutLength

/-! The word estimate following Theorem A. Grow a finite set of
targets until it contains n+1 points or is closed under the
two-step walks through one input. -/
open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {A B : Set X} {S : Set G} {n : ℕ}

variable (p : Packing G A B (Fin (n+1)) (Fin n))

def holes (D : Set X) := {z : D × Fin (n+1) | ¬ used p z.1.val z.2}

lemma isolated_room {D : Set X} {x : X} (hx : x ∈ D)
    (stable : ∀ y ∈ A, ∀ i, (p.step i y).1 • y ∈ D → ∀ j, (p.step j y).1 • y ∈ D) :
    Nonempty (Fin (n+1) ↪ holes p D) := by
  let U := {y | y ∈ A ∧ ∃ i, (p.step i y).1 • y ∈ D}
  let q : Packing G U D (Fin (n+1)) (Fin n) :=
    ⟨p.step,p.lc,fun j y hy => by
      obtain ⟨a,i,h⟩ := hy
      exact stable y a i h j,fun i j y z hy hz => p.inj i j y z hy.1 hz.1⟩
  obtain ⟨v⟩ := room q x hx
  let f (u : vacant q x) : holes p D :=
    ⟨(⟨u.val.1.val,u.val.1.property.1⟩,u.val.2),by
      rintro ⟨i,y,a,e,h⟩
      exact u.property ⟨i,y,⟨a,i,h.symm ▸ u.val.1.property.1⟩,e,h⟩⟩
  have inj : Function.Injective f := by
    intro y z eq
    exact Subtype.ext (Prod.ext (Subtype.ext
      (congrArg (fun t : holes p D => t.val.1.val) eq))
      (congrArg (fun t : holes p D => t.val.2) eq))
  exact ⟨v.trans ⟨_,inj⟩⟩

def Close (S : Set G) (x : X) (n : ℕ) (D : Set X) :=
  ∀ y ∈ D, ∃ g : G, Words S (2*n) g ∧ g • y = x

lemma nearby_room (hp : ∀ i y, Words S 1 (p.step i y).1) {x : X} (hx : x ∈ B) :
    ∃ D ⊆ B, Close S x n D ∧ Nonempty (Fin (n+1) ↪ holes p D) := by
  let goal := ∃ D ⊆ B, Close S x n D ∧ Nonempty (Fin (n+1) ↪ holes p D)
  have step (k : ℕ) (hk : k ≤ n) : goal ∨
      ∃ D : Finset X, x ∈ D ∧ ↑D ⊆ B ∧ Close S x k D ∧ D.card = k+1 := by
    induction k with
    | zero =>
      right
      refine ⟨{x},by simp,by simpa,?_,by simp⟩
      intro y hy
      obtain rfl := Finset.mem_singleton.mp hy
      exact ⟨1,Words.one _,one_smul _ _⟩
    | succ k ih =>
      obtain h|⟨D,d,b,c,e⟩ := ih (by omega)
      · exact .inl h
      by_cases h : ∀ y ∈ A, ∀ i, (p.step i y).1 • y ∈ (D : Set X) →
          ∀ j, (p.step j y).1 • y ∈ (D : Set X)
      · left
        refine ⟨D,b,?_,isolated_room p d h⟩
        intro y hy
        obtain ⟨g,l,t⟩ := c y hy
        exact ⟨g,l.mono (by omega),t⟩
      push Not at h
      obtain ⟨y,a,i,u,j,v⟩ := h
      right
      let z := (p.step j y).1 • y
      refine ⟨insert z D,Finset.mem_insert_of_mem d,?_,?_,by
        rw [Finset.card_insert_of_notMem v,e]⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl|m
        · exact p.into _ _ a
        exact b m
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|m
      · obtain ⟨g,l,t⟩ := c _ u
        refine ⟨g * ((p.step i y).1 * (p.step j y).1⁻¹),
          (l.mul ((hp i y).mul (hp j y).inv)).mono (by omega),?_⟩
        rw [mul_smul,mul_smul,inv_smul_smul,t]
      obtain ⟨g,l,t⟩ := c w m
      exact ⟨g,l.mono (by omega),t⟩
  obtain h|⟨D,_,b,c,e⟩ := step n le_rfl
  · exact h
  let f : Fin (n+1) ≃ D := (Fintype.equivFinOfCardEq
    (show Fintype.card D = n+1 by simpa using e)).symm
  exact ⟨D,b,c,⟨⟨fun i => ⟨(f i,Fin.last n),last_unused p _⟩,
    fun _ _ eq => f.injective (congrArg (fun t : holes p D => t.val.1) eq)⟩⟩⟩

end Paper9.Cut
