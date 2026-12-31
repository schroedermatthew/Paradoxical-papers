import Paper7.LayerColorStar

/-! # Paper 7, §14.3. A Borel proper edge coloring of the layered graph

For an edge at source `v` with label `i`, list all siblings and all
parents of `child j v i`. The second list includes the source itself.
The target reads the colors at those parents. The two parity classes
keep incoming and outgoing colors disjoint without a second choice.
-/

noncomputable section
open Function Paper7.Threshold Paper7.Ordering

namespace Paper7.Layer
namespace EdgeColors

variable {G : Type} [Group G] [Countable G] {n : ℕ} [NeZero n]
    (j : Fin (n+1) → Cyclic n × G →* G)

private def arrivals (out : Site j → Fin (n+1) → Palette n) (v : Site j)
    (b : Cyclic n) : Palette n :=
  match v.val.1.getLast? with
  | none => boundary b
  | some i => out (parent j v b) i

private theorem arrivals_child (out : Site j → Fin (n+1) → Palette n)
    (v : Site j) (i : Fin (n+1)) (b : Cyclic n) :
    arrivals j out (child j v i) b = out (parent j (child j v i) b) i := by
  simp [arrivals]

private theorem arrivals_sep (c : Site j → Fin (n+1) → Tint n) (v : Site j)
    (b : Cyclic n) (i : Fin (n+1)) :
    arrivals j (fun u l => stripe u.val.1.length (c u l)) v b ≠
      stripe v.val.1.length (c v i) := by
  rw [← site_self j v]
  generalize v.val.1 = w
  induction w using List.reverseRecOn with
  | nil => exact Ne.symm (stripe_ne 0 _ _)
  | append_singleton w k _ =>
    rw [← child_site,arrivals_child]
    simp only [child_site,parent_site,site_word,List.length_append,List.length_singleton]
    exact stripe_ne _ _ _

private theorem arrivals_inj (hj : ∀ i, Injective (j i))
    (c : Site j → Fin (n+1) → Tint n)
    (proper : ∀ i b x, c x i = c (parent j (child j x i) b) i →
      x = parent j (child j x i) b) (v : Site j) :
    Injective (arrivals j (fun u l => stripe u.val.1.length (c u l)) v) := by
  rw [← site_self j v]
  generalize v.val.1 = w
  induction w using List.reverseRecOn with
  | nil => exact boundary_inj
  | append_singleton w i _ =>
    rw [← child_site]
    let u := site j w v.val.2
    intro b d e
    rw [arrivals_child,arrivals_child] at e
    have same : c (parent j (child j u i) b) i = c (parent j (child j u i) d) i := by
      change stripe (parent j (child j u i) b).val.1.length _ =
        stripe (parent j (child j u i) d).val.1.length _ at e
      have level (a) : (parent j (child j u i) a).val.1 = w := by
        simp [u]
      rw [level,level] at e
      exact stripe_inj _ e
    apply parent_inj j hj (child j u i) (by simp)
    have h := proper i d (parent j (child j u i) b)
    rw [child_parent_child] at h
    exact h same

variable [MeasurableSpace (List (Fin (n+1)))] [MeasurableSingletonClass (List (Fin (n+1)))]

private theorem measurable_arrivals (out : Site j → Fin (n+1) → Palette n)
    (mo : ∀ i, Measurable (fun v => out v i)) (b : Cyclic n) :
    Measurable (fun v => arrivals j out v b) := by
  let f (w : List (Fin (n+1))) (v : Site j) :=
    match w.getLast? with
    | none => boundary b
    | some i => out (parent j v b) i
  have m (w) : Measurable (f w) := by
    cases e : w.getLast? with
    | none => simp [f,e]
    | some i => simpa [f,e,Function.comp_def] using (mo i).comp (measurable_parent j b)
  exact measurable_switch (a := fun v : Site j => v.val.1)
    (fun w => measurable_subtypeVal.fst (measurableSet_singleton w)) f m

end EdgeColors
open EdgeColors

/-- The coloring uses `4*n` of the available `4*n+1` colors, including
the incoming boundary edges at every bottom vertex. -/
theorem coloring {G : Type} [Group G] [Countable G] {n : ℕ} [NeZero n]
    [MeasurableSpace (List (Fin (n+1)))] [MeasurableSingletonClass (List (Fin (n+1)))]
    (j : Fin (n+1) → Cyclic n × G →* G) (hj : ∀ i, Injective (j i)) :
    Nonempty (Coloring j) := by
  let v := fun i b x => parent j (child j x i) b
  have mv : ∀ i b, Measurable (v i b) :=
    fun i b => (measurable_parent j b).comp (measurable_child j i)
  have sym : ∀ i b x, ∃ a, v i a (v i b x) = x := by
    intro i b x
    obtain ⟨a,h⟩ := exists_parent j x i
    exact ⟨a,by unfold v; rw [child_parent_child,h]⟩
  obtain ⟨c,mc,inj,pr⟩ := tint v mv (fun i x => exists_parent j x i) sym
  let out := fun u : Site j => fun l => stripe u.val.1.length (c u l)
  have mo (i) : Measurable (fun u => out u i) := by
    exact measurable_switch (a := fun u : Site j => u.val.1)
      (fun w => measurable_subtypeVal.fst (measurableSet_singleton w))
      (fun w u => stripe w.length (c u i))
      (fun w => (measurable_of_finite (stripe (n := n) w.length)).comp (mc i))
  exact ⟨⟨out,arrivals j out,mo,measurable_arrivals j out mo,
    fun u => (stripe_inj _).comp (inj u),arrivals_inj j hj c pr,arrivals_sep j c,
    arrivals_child j out⟩⟩

end Paper7.Layer
