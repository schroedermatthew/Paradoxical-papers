import Paper5.Basic
import Paper5.Splitting

/-!
# Descent in a filtration by regular modules

Relations at a stage use only functions at that stage. The lift need
not split the quotient. Its kernel *modulo the preceding stage* is
described by the first differential. The resulting cycle can be removed
when the sequence stays exact after taking coinvariants.
-/

noncomputable section
namespace Paper5.Forest
variable {Γ A Q D B : Type*} [AddCommGroup A] [AddCommGroup Q] [AddCommGroup D] [AddCommGroup B]

def relations (ρ : Γ → A →+ A) (H : AddSubgroup A) :=
  AddSubgroup.closure {x | ∃ g y, y ∈ H ∧ x = y - ρ g y}

theorem difference {ρ : Γ → A →+ A} {H : AddSubgroup A} (g : Γ) {y : A} (hy : y ∈ H) :
    y - ρ g y ∈ relations ρ H :=
  AddSubgroup.subset_closure ⟨g,y,hy,rfl⟩

theorem relations_mono (ρ : Γ → A →+ A) {H K : AddSubgroup A} (le : H ≤ K) :
    relations ρ H ≤ relations ρ K := by
  unfold relations
  apply AddSubgroup.closure_mono
  rintro _ ⟨g,y,hy,rfl⟩
  exact ⟨g,y,le hy,rfl⟩

theorem relations_le {ρ : Γ → A →+ A} {H : AddSubgroup A}
    (h : ∀ g, ∀ x ∈ H, ρ g x ∈ H) : relations ρ H ≤ H := by
  rw [relations,AddSubgroup.closure_le]
  rintro _ ⟨g,y,hy,rfl⟩
  exact H.sub_mem hy (h _ _ hy)

/-- Edge chains give generators over the previous stage, and vertex
boundaries give all their relations. -/
structure Presentation (ρ : Γ → A →+ A) (σ : Γ → Q →+ Q) (H K : AddSubgroup A)
    (u : Q →+ A) (d : D →+ Q) : Prop where
  stable : ∀ g, ∀ x ∈ H, ρ g x ∈ H
  commute : ∀ g x, u (σ g x) = ρ g (u x)
  lift : ∀ x ∈ K, ∃ q, x - u q ∈ H
  kernel : ∀ q, u q ∈ H ↔ ∃ y, d y = q

variable {ρ : Γ → A →+ A} {σ : Γ → Q →+ Q} {H K : AddSubgroup A}
  {u : Q →+ A} {d : D →+ Q} {τ : Γ → D →+ D}

theorem Presentation.lift_relation (P : Presentation ρ σ H K u d)
    {x : A} (hx : x ∈ relations ρ K) :
    ∃ q ∈ relations σ ⊤, x - u q ∈ relations ρ H := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g,y,hy,rfl⟩ := hx
    obtain ⟨q,hq⟩ := P.lift y hy
    refine ⟨q - σ g q, difference g (AddSubgroup.mem_top q), ?_⟩
    rw [map_sub,P.commute,sub_sub_sub_comm,← map_sub]
    exact difference g hq
  | zero => exact ⟨0,(relations σ ⊤).zero_mem,by simp⟩
  | add x y _ _ ih ik =>
    obtain ⟨a,ha,e⟩ := ih
    obtain ⟨b,hb,f⟩ := ik
    refine ⟨a+b,(relations σ ⊤).add_mem ha hb,?_⟩
    rw [map_add,add_sub_add_comm]
    exact (relations ρ H).add_mem e f
  | neg x _ ih =>
    obtain ⟨a,ha,e⟩ := ih
    refine ⟨-a,(relations σ ⊤).neg_mem ha,?_⟩
    rw [map_neg, neg_sub_neg]
    simpa only [neg_sub] using (relations ρ H).neg_mem e

/-- Lift a relation one layer to a cycle without assuming it is a boundary. -/
theorem Presentation.cycle (P : Presentation ρ σ H K u d)
    {x : A} (h : x ∈ H) (hx : x ∈ relations ρ K) :
    ∃ c, d c ∈ relations σ ⊤ ∧ x - u (d c) ∈ relations ρ H := by
  obtain ⟨q,hq,e⟩ := P.lift_relation hx
  have hq' : u q ∈ H := by
    simpa using H.sub_mem h (relations_le P.stable e)
  obtain ⟨c,rfl⟩ := (P.kernel q).mp hq'
  exact ⟨c,hq,e⟩

theorem Presentation.descend (P : Presentation ρ σ H K u d)
    (comm : ∀ g x, d (τ g x) = σ g (d x))
    (exactAt : ∀ c, d c ∈ relations σ ⊤ → ∃ y ∈ relations τ ⊤, d y = d c)
    {x : A} (h : x ∈ H) (hx : x ∈ relations ρ K) : x ∈ relations ρ H := by
  obtain ⟨c,hc,he⟩ := P.cycle h hx
  obtain ⟨y,hy,eq⟩ := exactAt c hc
  rw [← eq] at he
  have aux : u (d y) ∈ relations ρ H := by
    clear he eq
    induction hy using AddSubgroup.closure_induction with
    | mem _ hz =>
      obtain ⟨g,z,_,rfl⟩ := hz
      rw [map_sub,comm,map_sub,P.commute]
      exact difference g ((P.kernel _).mpr ⟨z,rfl⟩)
    | zero => simp
    | add _ _ _ _ ih ik => rw [map_add,map_add]; exact (relations ρ H).add_mem ih ik
    | neg _ _ ih => rw [map_neg,map_neg]; exact (relations ρ H).neg_mem ih
  simpa using (relations ρ H).add_mem he aux


/-- It suffices to lift a class of ordered chains and represent the
unordered quotient both ways. Here left and right give the two
projections of an ordered chain. The kernel comparisons are exactly
the two iterated quotients by the commuting actions. -/
structure DoubleQuotient (τ : Γ → D →+ D) (P M T : Type*) [Group P]
    [AddCommGroup M] [AddCommGroup T] where
  left : T →+ D
  right : T →+ (P → M)
  ontoLeft : Function.Surjective left
  ontoRight : Function.Surjective right
  compare : ∀ t, left t ∈ relations τ ⊤ ↔ right t ∈ Regular.rel P M

/-- Transport integral exactness for regular modules to a double quotient. The last hypothesis gives representatives of the
degree-two boundaries and uses the chain identity. -/
theorem transfer {P : Type*} [Group P] [Fintype P]
    {M : ℕ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module.Free ℤ (P → M i)]
    (δ : ∀ i : ℕ, (P → M (i+1)) →+ (P → M i))
    (hd : ∀ i, Regular.equivariant (δ i)) (zero : ∀ i x, δ i (δ (i+1) x) = 0)
    (ex : ∀ i x, δ i x = 0 → ∃ y, δ (i+1) y = x)
    {n : ℕ} (top : ∀ x, δ n x = 0 → x = 0)
    {T U : Type*} [AddCommGroup T] [AddCommGroup U]
    (q : DoubleQuotient τ P (M 1) T) (r : DoubleQuotient σ P (M 0) U)
    (a : T →+ U) (h₁ : ∀ t, r.left (a t) = d (q.left t))
    (h₂ : ∀ t, r.right (a t) = δ 0 (q.right t))
    (boundary : ∀ y, ∃ t, q.right t = δ 1 y ∧ d (q.left t) = 0)
    (c : D) (hc : d c ∈ relations σ ⊤) :
    ∃ y ∈ relations τ ⊤, d y = d c := by
  obtain ⟨x,rfl⟩ := q.ontoLeft c
  rw [← h₁,r.compare,h₂] at hc
  obtain ⟨y,hy⟩ := Regular.coinvariant_exact δ hd zero ex top 0 (Nat.zero_le _) _ hc
  obtain ⟨t,ht,hz⟩ := boundary y
  refine ⟨q.left (x-t),(q.compare _).mpr ?_,?_⟩
  · rwa [map_sub,ht]
  · rw [map_sub,map_sub,hz,sub_zero]

theorem finite_stage (ρ : Γ → A →+ A) {F : ℕ → AddSubgroup A} (mono : Monotone F)
    (cover : ∀ x, ∃ n, x ∈ F n) {x : A} (h : x ∈ relations ρ ⊤) :
    ∃ n, x ∈ relations ρ (F n) := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨g,y,_,rfl⟩ := h
    obtain ⟨n,hn⟩ := cover y
    exact ⟨n,difference _ hn⟩
  | zero => exact ⟨0,(relations ρ (F 0)).zero_mem⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    exact ⟨max n m, (relations ρ _).add_mem (relations_mono ρ (mono (le_max_left _ _)) hn)
      (relations_mono ρ (mono (le_max_right _ _)) hm)⟩
  | neg _ _ hx =>
    obtain ⟨n,hn⟩ := hx
    exact ⟨n,(relations ρ _).neg_mem hn⟩

/-- Remove every layer above the first. Both the finite stage and the
cycles used in each descent are obtained inside the proof. -/
theorem first_layer {F : ℕ → AddSubgroup A} (mono : Monotone F)
    (cover : ∀ x, ∃ n, x ∈ F n)
    (step : ∀ n, ∀ x ∈ F (n+1), x ∈ relations ρ (F (n+2)) → x ∈ relations ρ (F (n+1)))
    {x : A} (h : x ∈ F 0) (hx : x ∈ relations ρ ⊤) : x ∈ relations ρ (F 1) := by
  obtain ⟨n,hn⟩ := finite_stage ρ mono cover hx
  have aux (j : ℕ) : x ∈ relations ρ (F (j+1)) → x ∈ relations ρ (F 1) := by
    induction j with
    | zero => exact id
    | succ j ih => exact fun e => ih (step j _ (mono (Nat.zero_le _) h) e)
  exact aux n (relations_mono ρ (mono (Nat.le_succ n)) hn)

variable {X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]

def action (g : Γ) : C(X, ℤ) →+ C(X, ℤ) where
  toFun := pull g
  map_zero' := rfl
  map_add' _ _ := rfl

theorem relations_top : relations (action (Γ := Γ) (X := X)) ⊤ = differences Γ X := by
  unfold relations differences
  congr 1
  ext x
  simp [action]
  rfl

end Paper5.Forest
