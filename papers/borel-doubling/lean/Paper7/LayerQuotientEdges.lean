import Paper7.LayerQuotient

/-!
# Paper 7, §14.3. Identifying incidence from arbitrary labels

The representative used to enumerate parents may differ from the
label used to read a selected path. Both index the same set of inputs.
-/

open Function Set
namespace Paper7.Layer

variable {G I : Type} [Group G] [Countable G] {n : ℕ} [NeZero n]
    (j : I → Cyclic n × G →* G)

theorem site_invariant : ClassInvariant j (site j) :=
  fun w g hg x => (site_eq j w _ _).mpr (rep_invariant j w g hg x)

theorem observe_invariant {T : Sort*} (read : Site j → T) :
    ClassInvariant j (fun w x => read (site j w x)) :=
  fun w g hg x => congrArg read (site_invariant j w g hg x)

theorem incoming_iff (w : List I) (i : I) (x : free G) (v : Site j) (a : I) :
    child j v a = site j (w ++ [i]) x ↔
      a = i ∧ ∃ b, v = site j w (arm j w i b • x) := by
  constructor
  · intro e
    have hword : v.val.1 ++ [a] = w ++ [i] := congrArg (fun p : Site j => p.val.1) e
    obtain ⟨hw,ha⟩ := List.append_inj' hword rfl
    have hai : a = i := (List.cons.inj ha).1
    subst a
    rw [child,hw,site_eq,rep_snoc_fiber] at e
    obtain ⟨b,hb⟩ := e
    refine ⟨rfl,b,?_⟩
    calc
      v = site j v.val.1 v.val.2 := (site_self j _).symm
      _ = _ := by rw [hw,site_eq]; exact hb
  · rintro ⟨rfl,b,rfl⟩
    rw [child_site]
    exact site_invariant j _ _ (arm_mem j w a b) x

theorem parents_distinct (hj : ∀ i, Injective (j i)) (w : List I) (i : I) (x : free G) :
    Injective (fun b => site j w (arm j w i b • x)) :=
  fun _ _ he => parent_injective j hj w i x ((site_eq j _ _ _).mp he)

theorem incoming_unique (hj : ∀ i, Injective (j i)) (w : List I) (i : I)
    (x : free G) (v : Site j) (a : I) :
    child j v a = site j (w ++ [i]) x ↔
      a = i ∧ ∃! b, v = site j w (arm j w i b • x) := by
  rw [incoming_iff]
  constructor
  · rintro ⟨ha,b,hb⟩
    exact ⟨ha,b,hb,fun c hc => parents_distinct j hj w i x (hc.symm.trans hb)⟩
  · exact fun h => ⟨h.1,h.2.exists⟩

theorem parent_range (w : List I) (i : I) (x : free G) :
    range (parent j (site j (w ++ [i]) x)) =
      range (fun b => site j w (arm j w i b • x)) := by
  ext v
  constructor
  · rintro ⟨b,rfl⟩
    have e := child_parent_child j (site j w x) i b
    rw [child_site] at e
    obtain ⟨a,ha⟩ := ((incoming_iff j w i x _ _).mp e).2
    exact ⟨a,ha.symm⟩
  · rintro ⟨b,rfl⟩
    have e := (incoming_iff j w i x _ i).mpr ⟨rfl,b,rfl⟩
    obtain ⟨a,ha⟩ := exists_parent j (site j w (arm j w i b • x)) i
    rw [e] at ha
    exact ⟨a,ha⟩

end Paper7.Layer
