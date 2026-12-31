import Paper4.Words
import Paper5.GroveFamily
import Paper5.GroveChoice

/-!
# The coset forest of Theorem C(a), §9.2

The copy of the free group in each left coset gives the vertices in
that tree. A vertex with longest reduced word in a finite subset has
at most one neighbor there, since only its last letter can cancel.
-/

noncomputable section
namespace Paper5.FixedGrove
open Paper4 Grove Classical

variable {Γ κ : Type} [Group Γ] (ρ : FreeGroup κ →* Γ) (hρ : Function.Injective ρ)

abbrev vertex (g : Γ) : V Γ Unit := ⟨g, ()⟩

def step (v : V Γ Unit) (l : κ × Bool) :=
  vertex (v.pos * ρ (FreeGroup.mk [l]))

def forward (v w : V Γ Unit) := ∃ i : κ, w = step ρ v (i,true)

theorem back (v : V Γ Unit) (l : κ × Bool) : step ρ (step ρ v l) (bar l) = v := by
  change vertex (v.pos * ρ (FreeGroup.mk [l]) * ρ (FreeGroup.mk [bar l])) = v
  rw [mk_bar,map_inv,mul_inv_cancel_right]

include hρ in
theorem step_injective (v : V Γ Unit) : Function.Injective (step ρ v) := by
  intro a b e
  have h : FreeGroup.mk [a] = FreeGroup.mk [b] :=
    hρ (mul_left_cancel (congrArg V.pos e))
  simpa using congrArg FreeGroup.toWord h

theorem neighbors (v w : V Γ Unit) :
    forward ρ v w ∨ forward ρ w v ↔ ∃ l, w = step ρ v l := by
  constructor
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,rfl⟩
    · exact ⟨_,(back ρ w (i,true)).symm⟩
  rintro ⟨⟨i,_|_⟩,rfl⟩
  · exact .inr ⟨i,(back ρ v (i,false)).symm⟩
  · exact .inl ⟨i,rfl⟩

theorem step_smul (g : Γ) (v : V Γ Unit) (l : κ × Bool) :
    step ρ (g • v) l = g • step ρ v l := by
  change vertex (g * v.pos * _) = vertex (g * (v.pos * _))
  rw [mul_assoc]

private theorem shorter (u : FreeGroup κ) (l : κ × Bool)
    (h : (u * FreeGroup.mk [l]).toWord.length ≤ u.toWord.length) :
    u.toWord.getLast? = some (bar l) := by
  obtain ⟨i,b⟩ := l
  rw [FreeGroup.toWord_mul_mk_eq] at h
  split at h
  · assumption
  · simp at h

include hρ in
theorem leaf (U : Finset (V Γ Unit)) (hu : U.Nonempty) :
    ∃ v ∈ U, ∀ a b, a ∈ U → b ∈ U →
      (forward ρ v a ∨ forward ρ a v) → (forward ρ v b ∨ forward ρ b v) → a = b := by
  obtain ⟨p,hp⟩ := hu
  let atWord (u : FreeGroup κ) := vertex (p.pos * ρ u)
  have hi : Function.Injective atWord := fun _ _ e => hρ (mul_left_cancel (congrArg V.pos e))
  let D := (U.finite_toSet.preimage hi.injOn).toFinset
  have mem (u) : u ∈ D ↔ atWord u ∈ U := Set.Finite.mem_toFinset _
  have one : (1 : FreeGroup κ) ∈ D := (mem _).mpr (by simpa [atWord,vertex] using hp)
  obtain ⟨u,hu,hm⟩ := D.exists_max_image (fun g => g.toWord.length) ⟨1,one⟩
  have last (l) (h : step ρ (atWord u) l ∈ U) : u.toWord.getLast? = some (bar l) := by
    apply shorter
    exact hm _ ((mem _).mpr (by simpa [step,atWord,vertex,mul_assoc] using h))
  refine ⟨atWord u,(mem _).mp hu,fun a b ha hb ea eb => ?_⟩
  obtain ⟨l,rfl⟩ := (neighbors ρ _ _).mp ea
  obtain ⟨r,rfl⟩ := (neighbors ρ _ _).mp eb
  exact congrArg _ (bar_injective (Option.some.inj ((last l ha).symm.trans (last r hb))))

variable (X : Type) [TopologicalSpace X] [MulAction Γ X] [Fintype κ] [Nontrivial κ]

/-- One layer, with one orbit of positive edges for each basis element. -/
def hypotheses : Hypotheses Γ X Unit where
  active _ _ := True
  edge _ := forward ρ
  reps := Finset.univ.image fun i => (vertex 1, step ρ (vertex 1) (i,true))
  cover := by
    rintro _ v _ ⟨i,rfl⟩
    refine ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,v.pos,?_⟩
    have e : v.pos • vertex (1 : Γ) = v := by
      change vertex (v.pos * 1) = _
      rw [mul_one]
    exact Prod.ext e ((step_smul ρ _ _ _).symm.trans (by rw [e]))
  cl := by
    intro e _
    by_cases h : forward ρ e.1 e.2 <;> simp [h,isClopen_univ,isClopen_empty]
  eqv := by
    intro g x v w
    simp only [forward,step_smul,(MulAction.injective g).eq_iff]
  ends _ := ⟨trivial,trivial⟩
  asymm := by
    rintro _ v _ ⟨i,rfl⟩ ⟨j,he⟩
    have e := step_injective ρ hρ _ ((back ρ v (i,true)).trans he)
    cases e
  branching := by
    intro _ v _
    obtain ⟨i,j,ne⟩ := exists_pair_ne κ
    exact ⟨_,_,⟨i,rfl⟩,⟨j,rfl⟩,fun e => ne (congrArg Prod.fst (step_injective ρ hρ v e))⟩
  leaf _ := leaf ρ hρ

variable [ContinuousConstSMul Γ X]

abbrev forest := (hypotheses ρ hρ X).family

/-- The tree through `v` has the left coset of the embedded group as
its vertex set. -/
theorem component (x : X) (v w : V Γ Unit) :
    (forest ρ hρ X).Linked x v w ↔ ∃ u, w.pos = v.pos * ρ u := by
  let F := forest ρ hρ X
  constructor
  · intro h
    induction h with
    | self => exact ⟨1,by simp⟩
    | @edge p q _ he ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨l,rfl⟩ := (neighbors ρ _ _).mp he
      exact ⟨u * FreeGroup.mk [l],by simp [step,vertex,hu,mul_assoc]⟩
  have reach (p : V Γ Unit) (u : FreeGroup κ) : F.Linked x p (vertex (p.pos * ρ u)) := by
    induction u using FreeGroup.induction_on generalizing p with
    | one => rw [map_one,mul_one]; exact .self
    | of i => exact Family.Linked.edge .self ((neighbors ρ _ _).mpr ⟨(i,true),rfl⟩)
    | inv_of i _ =>
      rw [map_inv]
      exact Family.Linked.edge .self ((neighbors ρ _ _).mpr ⟨(i,false),by
        change vertex (p.pos * (ρ (FreeGroup.of i))⁻¹) = vertex (p.pos * ρ (FreeGroup.of i)⁻¹)
        rw [map_inv]⟩)
    | mul g h hg hh =>
      rw [map_mul,←mul_assoc]
      exact (hg p).trans (hh _)
  rintro ⟨u,hu⟩
  have h := reach v u
  rw [←hu] at h
  exact h

/-- Both signs of each letter give distinct neighbors. -/
theorem degree (x : X) (v : V Γ Unit) :
    (((forest ρ hρ X).nbr v).filter ((forest ρ hρ X).adj x v)).card = 2 * Fintype.card κ := by
  let F := forest ρ hρ X
  have e : (F.nbr v).filter (F.adj x v) = Finset.univ.image (step ρ v) := by
    ext w
    rw [Finset.mem_filter,and_iff_right_of_imp (fun h : F.adj x v w => F.bound h)]
    exact (neighbors ρ v w).trans (by simp [eq_comm])
  rw [e,Finset.card_image_of_injective _ (step_injective ρ hρ v),Finset.card_univ]
  simp [mul_comm]

/-- The outdegree is the rank of the free group, so the forest has type
one less. In §9.2 the rank is `n + 2`, with period `n + 1`. -/
theorem typeK : (forest ρ hρ X).TypeK ((Fintype.card κ : ℤ) - 1) := by
  intro x v
  let F := forest ρ hρ X
  have ha : F.active x v := ((hypotheses ρ hρ X).active_iff x v).mpr trivial
  have e : (F.nbr v).filter (F.edge x v) =
      Finset.univ.image (fun i : κ => step ρ v (i,true)) := by
    ext w
    constructor
    · intro h
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp h).2
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩
    intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    have he : F.edge x v (step ρ v (i,true)) := ⟨i,rfl⟩
    exact Finset.mem_filter.mpr ⟨F.bound (.inl he),he⟩
  refine ⟨ha,?_⟩
  change F.rank v x = _
  rw [F.rank_apply,Family.r,ite_eq_left ha,e,Finset.card_image_of_injective _ (fun _ _ he =>
    congrArg Prod.fst (step_injective ρ hρ v he)),Finset.card_univ]

end Paper5.FixedGrove
