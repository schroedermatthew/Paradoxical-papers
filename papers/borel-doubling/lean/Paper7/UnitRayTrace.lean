import Paper7.UnitRayBase

/-! # Paper 7, §13.3. Selecting precisely the forward orbits of the holes

The kth layer consists of the vertices at distance k along the selected
rays. These layers are Borel images under injective maps. Choosing a
color is a separate finite Borel choice, since two distinct colors could
lead to the same rooted type.
-/

noncomputable section
open Function Set Classical Paper7.Threshold
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame.UnitRay
variable {n : ℕ}

def level (f : X n → X n) (k : ℕ) := f^[k] '' (range f)ᶜ

def support (f : X n → X n) := ⋃ k, level f k

variable {f : X n → X n}

theorem measurable_level (hf : Measurable f) (hi : Injective f) (k : ℕ) :
    MeasurableSet (level f k) := by
  let : MetricSpace (X n) := TopologicalSpace.metrizableSpaceMetric _
  exact ((hf.iterate k).measurableEmbedding (hi.iterate k)).measurableSet_image'
    (hf.measurableEmbedding hi).measurableSet_range.compl

theorem level_iff (hi : Injective f) (k : ℕ) (x : X n) :
    x ∈ level f k ↔ x ∈ range f^[k] ∧ x ∉ range f^[k+1] := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨mem_range_self _,?_⟩
    rintro ⟨b,hb⟩
    rw [iterate_succ_apply] at hb
    exact ha ⟨b,hi.iterate k hb⟩
  · rintro ⟨⟨a,rfl⟩,ha⟩
    refine ⟨a,?_,rfl⟩
    rintro ⟨b,rfl⟩
    exact ha ⟨b,iterate_succ_apply f k b⟩

theorem occupied {a : X n} (ha : a ∉ range f) (k : ℕ) : f^[k] a ∈ support f :=
  mem_iUnion.mpr ⟨k,a,ha,rfl⟩

theorem advances {x : X n} (hi : Injective f) (hx : x ∈ support f) :
    f x ∈ support f ∧ f x ≠ x := by
  obtain ⟨k,a,ha,rfl⟩ := mem_iUnion.mp hx
  rw [← iterate_succ_apply' f k a]
  refine ⟨occupied ha _,fun e => ?_⟩
  exact (Nat.succ_ne_self k) (separate hi ha ha e).2

/-- The ray rule agrees with the given compression on the rays, and has
exactly the original omitted types as its starts. -/
theorem of_compression (h : Within n 1 f) :
    ∃ r : Family n, (∀ x, r.pick x ≠ none ↔ x ∈ support f) ∧
      (∀ x ∈ support f, next r.pick x = f x) ∧
      ∀ x, Start r.pick x ↔ x ∉ range f := by
  have hi := h.2.1
  have ms : MeasurableSet (support f) := MeasurableSet.iUnion (measurable_level h.1 hi)
  have possible (x : X n) : ∃ i : Palette n, x ∈ support f → turn i x = f x := by
    by_cases hx : x ∈ support f
    · obtain ⟨w,hw,he⟩ := h.2.2.2 x
      cases w with
      | nil =>
        simp only [List.map_nil,List.prod_nil,one_smul] at he
        exact ((advances hi hx).2 he.symm).elim
      | cons i w =>
        have : w = [] := by simpa using hw
        subst w
        exact ⟨i,fun _ => by simpa using he⟩
    · exact ⟨0,fun e => (hx e).elim⟩
  obtain ⟨c,mc,ec⟩ := Ordering.finite_choice
    (fun x i => x ∈ support f → turn i x = f x)
    (fun i => by
      simp only [imp_iff_not_or]
      exact ms.compl.union (measurableSet_eq_fun (continuous_turn i).measurable h.1)) possible
  let p : Rule n := fun x => if x ∈ support f then some (c x) else none
  have hp (x) (i) : p x = some i ↔ x ∈ support f ∧ c x = i := by
    by_cases e : x ∈ support f <;> simp [p,e]
  have hu (x) : p x ≠ none ↔ x ∈ support f := by
    by_cases e : x ∈ support f <;> simp [p,e]
  have he (x) (i) (q : p x = some i) : turn i x = f x := by
    obtain ⟨a,rfl⟩ := (hp x i).mp q
    exact ec x a
  have hs (x) (hx : x ∈ support f) : next p x = f x :=
    (step ((hp x _).mpr ⟨hx,rfl⟩)).trans (ec x hx)
  have back (x) (i) (q : p (turn i x) = some i) : f (turn i x) = x :=
    (he _ _ q).symm.trans (invol i x)
  have first (x) (hx : x ∉ range f) : Start p x :=
    ⟨(hu x).mpr (occupied hx 0),fun i q => hx ⟨_,back x i q⟩⟩
  have start (x) : Start p x ↔ x ∉ range f := by
    refine ⟨?_,first x⟩
    rintro ⟨hx,hp'⟩ ⟨y,rfl⟩
    have hy : y ∈ support f := by
      obtain ⟨k,a,ha,ea⟩ := mem_iUnion.mp ((hu _).mp hx)
      cases k with
      | zero => exact (ha ⟨y,ea.symm⟩).elim
      | succ k =>
        rw [iterate_succ_apply'] at ea
        exact mem_iUnion.mpr ⟨k,a,ha,hi ea⟩
    apply hp' (c y)
    rw [← ec y hy,invol]
    exact (hp y _).mpr ⟨hy,rfl⟩
  refine ⟨⟨p,?_,?_,?_,?_,?_,?_⟩,hu,hs,start⟩
  · intro i
    simp only [hp]
    exact ms.inter (mc i)
  · intro x i q
    exact active.mp (by rw [he x i q]; exact (advances hi ((hp x i).mp q).1).2)
  · intro x i q
    rw [he _ _ q,hu]
    exact (advances hi ((hp x i).mp q).1).1
  · intro x i j qi qj
    have e := hi ((back x i qi).trans (back x j qj).symm)
    rw [e] at qi
    exact Option.some.inj (qi.symm.trans qj)
  · intro x hx
    obtain ⟨k,a,ha,rfl⟩ := mem_iUnion.mp ((hu x).mp hx)
    refine ⟨a,k,first a ha,?_⟩
    clear hx
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply',iterate_succ_apply' f,ih,hs _ (occupied ha k)]
  · intro x
    obtain ⟨g,hg⟩ := h.2.2.1 x
    exact ⟨g,first _ hg⟩

theorem iff_radius_one : Nonempty (Family n) ↔ ∃ f : X n → X n, Within n 1 f := by
  constructor
  · rintro ⟨r⟩
    exact ⟨_,r.compression⟩
  · rintro ⟨f,h⟩
    obtain ⟨r,_⟩ := of_compression h
    exact ⟨r⟩

end Paper7.TreeGame.UnitRay
