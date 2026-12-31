import Paper5.GroveCone

/-!
# Changing the future of a line

There is always a positive edge different from the parent direction.
After one such step all selected positive edges are children. Hence
a complete branch can avoid a bounded set of sufficiently distant tests.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {F : Family Γ X L} {x : X} {a b : V Γ L → Option (V Γ L)}
  {D E : V Γ L → Prop} {u v w p i j : V Γ L} {z : F.Stopped}
local notation "W" => V Γ L
structure Ray (F : Family Γ X L) (x : X) (a : W → Option W) (u : W) (R : W → Prop) : Prop where
  root : R u
  cone : ∀ v, R v → F.Below x a u v
  up : ∀ v i, F.Step x a v i → R i → i ≠ u → R v
  down : ∀ v, R v → ∃! i, F.Step x a v i ∧ R i

theorem pos_child (F : Family Γ X L) (x : X) (a : W → Option W) (hv : F.active x v) :
    ∃ i, F.edge x v i ∧ F.Step x a v i := by
  cases he : a v with
  | none =>
    obtain ⟨i,hi⟩ := hv
    exact ⟨i,hi,.inl hi,by simp [he]⟩
  | some l =>
    obtain ⟨i,hi,ne⟩ := F.alternative hv l
    exact ⟨i,hi,.inl hi,fun e => ne (Option.some.inj (e.symm.trans he))⟩

def preferred (F : Family Γ X L) (x : X) (a : W → Option W) (v : W) :=
  if hv : F.active x v then (F.pos_child x a hv).choose else v

theorem preferred_step (F : Family Γ X L) (x : X) (a : W → Option W) (hv : F.active x v) :
    F.Step x a v (F.preferred x a v) := by
  rw [preferred,dite_eq_left hv]
  exact (F.pos_child x a hv).choose_spec.2

inductive Trunk (F : Family Γ X L) (x : X) (a : W → Option W) (u : W) : W → Prop
  | root : Trunk F x a u u
  | step {v : W} : Trunk F x a u v → Trunk F x a u (F.preferred x a v)

theorem Trunk.live (hu : F.active x u) (h : F.Trunk x a u v) :
    F.active x v ∧ F.Below x a u v := by
  induction h with
  | root => exact ⟨hu,.self⟩
  | step _ ih =>
    have hi := F.preferred_step x a ih.1
    exact ⟨F.adj_active (F.adj_symm hi.1),.step hi ih.2⟩

theorem Trunk.prev (ha : ∀ v, F.ClosedAt x a v) (hu : F.active x u)
    (h : F.Trunk x a u i) (e : F.Step x a v i) (hn : i ≠ u) :
    F.Trunk x a u v ∧ i = F.preferred x a v := by
  cases h with
  | root => contradiction
  | step h =>
    obtain rfl := e.inject ha (F.preferred_step x a (h.live hu).1)
    exact ⟨h,rfl⟩

theorem trunk_branch (ha : ∀ v, F.ClosedAt x a v) (hu : F.active x u) :
    F.Ray x a u (F.Trunk x a u) := by
  refine ⟨.root,fun _ h => (h.live hu).2,fun _ _ e h he => (h.prev ha hu e he).1,
    fun v h => ⟨_,⟨F.preferred_step x a (h.live hu).1,.step h⟩,fun j hj => ?_⟩⟩
  refine (hj.2.prev ha hu hj.1 ?_).2
  exact fun eq => (show F.Below x a j v from eq.symm ▸ (h.live hu).2).cycle ha hj.1

theorem Ray.past {R : W → Prop} (ha : ∀ v, F.ClosedAt x a v) (hi : F.Step x a u i)
    (h : F.Ray x a i R) : F.Ray x a u (fun v => v = u ∨ R v) := by
  refine ⟨.inl rfl,?_,?_,?_⟩
  · rintro v (rfl|hv)
    · exact .self
    · exact (Below.step hi .self).join (h.cone _ hv)
  · rintro v j hj hv he
    have hr := hv.resolve_left he
    by_cases e : j = i
    · subst j; exact .inl (hj.inject ha hi)
    exact .inr (h.up v j hj hr e)
  · rintro v (rfl|hv)
    · refine ⟨i,⟨hi,.inr h.root⟩,fun j hj => ?_⟩
      have he := h.cone _ (hj.2.resolve_left (F.adj_ne hj.1.1).symm)
      exact ((he.back ha hj.1).resolve_right (Below.cycle ha hi)).symm
    · obtain ⟨j,hj,ej⟩ := h.down _ hv
      refine ⟨j,⟨hj.1,.inr hj.2⟩,fun t ht => ej t ⟨ht.1,ht.2.resolve_left ?_⟩⟩
      have e : F.Below x a u v := (Below.step hi .self).join (h.cone _ hv)
      exact fun et => (show F.Below x a t v by rwa [et]).cycle ha ht.1

def CanAvoid (F : Family Γ X L) (x : X) (a : W → Option W) (u : W) (N : ℕ) :=
  ∃ K : Finset W, ∀ L : Finset W, L.card ≤ N → Disjoint K L →
    ∃ R, F.Ray x a u R ∧ ∀ v ∈ L, ¬ R v

theorem avoid_neg (ha : ∀ v, F.ClosedAt x a v) (hu : F.active x u)
    (hn : ∀ i, F.edge x u i → a u ≠ some i) (N : ℕ) : F.CanAvoid x a u N := by
  induction N generalizing u with
  | zero =>
    refine ⟨∅,fun L hl _ => ⟨_,trunk_branch ha hu,?_⟩⟩
    obtain rfl : L = ∅ := Finset.card_eq_zero.mp (by omega)
    simp
  | succ N ih =>
    let I := {i : W | F.edge x u i}
    have hfin : I.Finite := (F.nbr u).finite_toSet.subset (fun _ h => F.bound (.inl h))
    let _ := hfin.fintype
    have h (i : I) : F.Step x a u i.val := ⟨.inl i.property,hn _ i.property⟩
    have hi (i : I) : F.CanAvoid x a i.val N := by
      apply ih (F.adj_active (F.adj_symm (h i).1))
      intro j hj
      rw [(h i).head ha]
      exact fun e => F.asymm i.property ((Option.some.inj e).symm ▸ hj)
    unfold CanAvoid at hi
    choose K hh using hi
    refine ⟨insert u (Finset.univ.biUnion K),fun L hl hd => ?_⟩
    let Q (i : I) := L.filter (F.Below x a i.val)
    obtain ⟨i,hi⟩ : ∃ i, (Q i).card ≤ N := by
      by_contra! h'
      have e (i : I) : Q i = L :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by have := h' i;omega)
      obtain ⟨i,hi⟩ := hu
      obtain ⟨j,hj,hn⟩ := F.alternative ⟨i,hi⟩ i
      let b : I := ⟨i,hi⟩
      let c : I := ⟨j,hj⟩
      obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (Q c).card by have := h' c;omega)
      have hw' : w ∈ Q b := by rwa [e b,←e c]
      exact hn ((Finset.mem_filter.mp hw).2.unique ha
        (Finset.mem_filter.mp hw').2 (h c) (h b))
    have he : Disjoint (K i) (Q i) := by
      apply Finset.disjoint_left.mpr
      intro v hv e
      exact Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hv⟩)) (Finset.mem_filter.mp e).1
    obtain ⟨r,hr,hn⟩ := hh i (Q i) hi he
    refine ⟨_,hr.past ha (h i),fun v hv e => ?_⟩
    rcases e with rfl|he
    · exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) hv
    · exact hn v (Finset.mem_filter.mpr ⟨hv,hr.cone _ he⟩) he

theorem avoid (ha : ∀ v, F.ClosedAt x a v) (hu : F.active x u) (N : ℕ) :
    F.CanAvoid x a u N := by
  obtain ⟨i,he,hi⟩ := F.pos_child x a hu
  obtain ⟨K,hK⟩ := avoid_neg ha (F.adj_active (F.adj_symm hi.1))
    (fun j hj => by rw [hi.head ha];exact fun e => F.asymm he ((Option.some.inj e).symm ▸ hj)) N
  refine ⟨insert u K,fun L hl hd => ?_⟩
  obtain ⟨r,hr,hn⟩ := hK L hl (Finset.disjoint_insert_left.mp hd).2
  exact ⟨_,hr.past ha hi,fun v hv e => e.elim
    (fun e => (Finset.disjoint_insert_left.mp hd).1 (e ▸ hv)) (hn v hv)⟩

end Paper5.Grove.Family
