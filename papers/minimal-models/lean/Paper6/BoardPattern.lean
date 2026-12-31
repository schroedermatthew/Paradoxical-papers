import Paper6.BoardView
import Paper6.MarkActual

/-! # Exact patterns and independent changes (§§5.2, 7.2, 7.4–7.5)

At a witness the incoming slots have to be copied even if their source
is outside the shape. All the equalities below are closed tests. -/

noncomputable section
namespace Paper6.Board
open Classical Set Function Topology Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F}

namespace Rules
variable (P)

/-- Which vertex to include in the seed besides the tested source. -/
def target (w : P.space) (p : Probe Γ) : Γ :=
  match p.2.2 with
  | none => p.1
  | some j => if h : j < Fintype.card (F.slot p.2.1) then
      P.endAt w.val.1.1 p.2.1 p.1 ((Fintype.equivFin _).symm ⟨j,h⟩)
    else p.1

def touches (A : Finset Γ) (w : P.space) (k : ℕ) (v : Γ) (s : F.slot k) : Prop :=
  v ∈ A ∨ P.endAt w.val.1.1 k v s ∈ A

def pattern (i : ℕ) (A : Finset Γ) (w : P.space) : Set P.space :=
  {y | (∀ k ≤ i, ∀ v ∈ A, y.val.2.1 k v = w.val.2.1 k v) ∧
       (∀ k ≤ i, ∀ v s, P.touches A w k v s → y.val.2.2 k v s = w.val.2.2 k v s)}

theorem pattern_closed (i : ℕ) (A : Finset Γ) (w : P.space) :
    IsClosed (P.pattern i A w) := by
  let T := {p : ℕ × Γ // p.1 ≤ i ∧ p.2 ∈ A}
  let U := {p : (Σ k, Γ × F.slot k) // p.1 ≤ i ∧ P.touches A w p.1 p.2.1 p.2.2}
  have e : P.pattern i A w =
      (⋂ p : T, {y : P.space | y.val.2.1 p.val.1 p.val.2 = w.val.2.1 p.val.1 p.val.2}) ∩
      ⋂ p : U, {y : P.space | y.val.2.2 p.val.1 p.val.2.1 p.val.2.2 =
        w.val.2.2 p.val.1 p.val.2.1 p.val.2.2} := by
    ext y
    simp only [pattern,mem_inter_iff,mem_iInter,mem_ofPred_eq]
    exact ⟨fun ⟨c,f⟩ => ⟨fun p => c _ p.property.1 _ p.property.2,
      fun p => f _ p.property.1 _ _ p.property.2⟩,
      fun ⟨c,f⟩ => ⟨fun k h v a => c ⟨(k,v),h,a⟩,
        fun k h v s a => f ⟨⟨k,v,s⟩,h,a⟩⟩⟩
  rw [e]
  exact (isClosed_iInter fun p => isClosed_eq (P.label_cont _ _) continuous_const).inter
    (isClosed_iInter fun p =>
      isClosed_eq ((continuous_apply _).comp (P.flow_cont _ _)) continuous_const)

theorem pattern_rows {i : ℕ} {A : Finset Γ} {w y : P.space} (h : y ∈ P.pattern i A w)
    (k : ℕ) (hk : k ≤ i) (v : Γ) (hv : v ∈ A) :
    P.readings.row y k v = P.readings.row w k v := by
  have f : y.val.2.2 k v = w.val.2.2 k v := funext fun s => h.2 k hk v s (.inl hv)
  simp only [readings,f,h.1 k hk v hv]

end Rules

variable {J : ℕ → Shape Γ} {w : ℕ → P.space} {X : SubMulAction Γ P.space}
  {S : Finset Γ} {D : Proper S} {E : ℕ → Set B}

def policy (P : Rules Γ B F) (J : ℕ → Shape Γ) (E : ℕ → Set B) (w : ℕ → P.space)
    (i : ℕ) : Set P.space :=
  P.readings.base ⁻¹' E i ∩ P.pattern i (J i).B (w i)

def fits (P : Rules Γ B F) (J : ℕ → Shape Γ) (w : ℕ → P.space)
    (r : B × Marks Γ) (k : ℕ) (f : Track Γ (Ltr F k)) : Prop :=
  P.legal r.1 k f ∧ ∀ i, k ≤ i → ∀ g ∈ marks r.2 i, ∀ v s,
    P.touches (J i).B (w i) k v s → f (g*v) s = (w i).val.2.2 k v s

def covered (J : ℕ → Shape Γ) (r : B × Marks Γ) (k : ℕ) : Set Γ :=
  ⋃ n, protectedAt J (marks r.2) k n

/-- The common marked stage limit. -/
def Limit (D : Proper S) (J : ℕ → Shape Γ) (E : ℕ → Set B) (w : ℕ → P.space)
    (X : SubMulAction Γ P.space) : Prop :=
  (X : Set P.space) = ⋂ n, markLocus D J E P.readings (policy P J E w) n

namespace Limit
variable (H : Limit D J E w X)
include H

theorem atStage (x : X) (n : ℕ) :
    x.val ∈ markLocus D J E P.readings (policy P J E w) n :=
  mem_iInter.mp (by rw [← H]; exact x.property) n

theorem obey (x : X) (i : ℕ) (g : Γ) (hg : g ∈ marks x.val.val.1.2 i) :
    g⁻¹ • x.val ∈ P.pattern i (J i).B (w i) :=
  ((H.atStage x (i+1)).1 i (Nat.lt_succ_self _) g hg).2.2

theorem row (x : X) (k : ℕ) : fits P J w x.val.val.1 k (x.val.val.2.2 k) := by
  refine ⟨x.val.property k,fun i hi g hg v s h => ?_⟩
  have e := (H.obey x i g hg).2 k hi v s h
  change x.val.val.2.2 k (g⁻¹⁻¹*v) s = _ at e
  rwa [inv_inv] at e

theorem prescribed (x : X) (k i : ℕ) (hi : k ≤ i) (g : Γ) (hg : g ∈ marks x.val.val.1.2 i)
    (v : Γ) (hv : v ∈ (J i).B) :
    x.val.val.2.1 k (g*v) = (w i).val.2.1 k v := by
  have e := (H.obey x i g hg).1 k hi v hv
  change x.val.val.2.1 k (g⁻¹⁻¹*v) = _ at e
  rwa [inv_inv] at e

/-- Put back any independently legal rows, keeping only the prescribed
labels. This proves sufficiency in §7.2 over the actual marked image. -/
theorem put (x : X) (c : Labels Γ) (f : Flows Γ F)
    (hc : ∀ k v, v ∈ covered J x.val.val.1 k → c k v = x.val.val.2.1 k v)
    (hf : ∀ k, fits P J w x.val.val.1 k (f k)) :
    ∃ y : X, y.val.val = (x.val.val.1,c,f) := by
  let z : P.space := ⟨(x.val.val.1,c,f),fun k => (hf k).1⟩
  suffices hz : z ∈ X from ⟨⟨z,hz⟩,rfl⟩
  change z ∈ (X : Set P.space)
  rw [show (X : Set P.space) = _ from H]
  refine mem_iInter.mpr fun n => ?_
  obtain ⟨a,b,d,e⟩ := H.atStage x n
  refine ⟨fun i hi g hg => ⟨(a i hi g hg).1,(a i hi g hg).2.1,?_,?_⟩,b,d,e⟩
  · intro k hk v hv
    change c k (g⁻¹⁻¹*v) = _
    rw [inv_inv,hc _ _ _,H.prescribed x k i hk g hg v hv]
    exact mem_iUnion.mpr ⟨n,i,hk,hi,g,hg,(mem_hole _ _ _ _).mpr ⟨v,hv,rfl⟩⟩
  · intro k hk v s hs
    change f k (g⁻¹⁻¹*v) s = _
    rw [inv_inv]
    exact (hf k).2 i hk g hg v s hs

theorem splice : (family X).CanSplice := by
  intro I x y e
  obtain ⟨b,l,_⟩ := (project_eq X ∅ x y).mp e
  let f : Flows Γ F := fun k => if pos k ∈ I then x.val.val.2.2 k else y.val.val.2.2 k
  have ok (k) : fits P J w x.val.val.1 k (f k) := by
    unfold f
    split
    · exact H.row x k
    · rw [b]; exact H.row y k
  obtain ⟨z,hz⟩ := H.put x x.val.val.2.1 f (fun _ _ _ => rfl) ok
  refine ⟨z,(project_eq X ∅ z x).mpr (by simp [hz]),?_,?_⟩
  · intro k hk; exact (project_eq X {k} z x).mpr (by simp [hz,f,hk])
  · intro k hk; exact (project_eq X {k} z y).mpr (by simp [hz,f,hk,b,l])

theorem vary (x : X) (two : ∀ k, ∃ f g, fits P J w x.val.val.1 k f ∧
    fits P J w x.val.val.1 k g ∧ f ≠ g) : (family X).VariableRows := by
  intro k
  obtain ⟨f,g,hf,hg,ne⟩ := two (ix k)
  have changeOne (a) (ha : fits P J w x.val.val.1 (ix k) a) :
      ∃ y : X, y.val.val =
        (x.val.val.1,x.val.val.2.1,update x.val.val.2.2 (ix k) a) := by
    refine H.put x _ _ (fun _ _ _ => rfl) ?_
    intro j
    by_cases e : j = ix k
    · subst j; rw [update_self]; exact ha
    · rw [update_of_ne e]; exact H.row x j
  obtain ⟨a,ha⟩ := changeOne _ hf
  obtain ⟨b,hb⟩ := changeOne _ hg
  refine ⟨a,b,(project_eq X ∅ a b).mpr (by simp [ha,hb]),?_,?_⟩
  · intro j hj
    have h : ix j ≠ ix k := fun e => hj (by simpa using congrArg pos e)
    exact (project_eq X {j} a b).mpr (by simp [ha,hb,h])
  · intro e
    exact ne (by simpa [ha,hb] using ((project_eq X {k} a b).mp e).2.2 k rfl)

end Limit
end Paper6.Board
