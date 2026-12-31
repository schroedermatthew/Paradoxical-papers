import Paper5.Charges

/-!
# Breaking cycles in an injective system of arrows (§8.2)

A finite set is cyclic if it is nonempty and every vertex in it can
send an arrow into the set. Incoming injectivity forces these arrows
to permute the set. In particular no two cyclic sets can disagree
about the bit that an arrow uses at a common vertex.

The charge is specified on cylinders imposing zero bits only. Their
values are 1 if there is no critical cycle, and 0 otherwise. This is
the marginal form of (20), avoiding the enumeration of the cycles.
-/

noncomputable section

namespace Paper5.Arrows
open Classical

variable {V C : Type}
variable (D : V → Bool → C → V)

def Inside (s : Finset V) : Prop :=
  ∀ v ∈ s, ∃ b c, D v b c ∈ s

def Permitted (β : V → Bool) : Prop :=
  ∀ s : Finset V, s.Nonempty → ¬ ∀ v ∈ s, ∃ c, D v (β v) c ∈ s

def Clear (s : Finset V) : Prop :=
  ∀ t : Finset V, t ⊆ s → t.Nonempty → ¬ ∀ v ∈ t, ∃ c, D v false c ∈ t

def Critical (v : V) : Prop :=
  ∃ t : Finset V, v ∈ t ∧ ∀ u ∈ t, ∃ c, D u false c ∈ t

def Unique : Prop :=
  ∀ v w b b' c c', D v b c = D w b' c' → v = w ∧ b = b' ∧ c = c'

variable {D}

theorem Inside.bits (hD : Unique D) {s : Finset V} (h : Inside D s)
    {v : V} {b b' : Bool} {c c' : C}
    (h₁ : D v b c ∈ s) (h₂ : D v b' c' ∈ s) : b = b' := by
  choose f g hf using fun w : s => h w w.property
  let p : s → s := fun w => ⟨_, hf w⟩
  have hi : Function.Injective p := fun _ _ e =>
    Subtype.ext (hD _ _ _ _ _ _ (congrArg Subtype.val e)).1
  obtain ⟨w, hw⟩ := (Finite.surjective_of_injective hi) ⟨_, h₁⟩
  obtain ⟨w', hw'⟩ := (Finite.surjective_of_injective hi) ⟨_, h₂⟩
  have eq := hD w v (f w) b (g w) c (congrArg Subtype.val hw)
  have eq' := hD w' v (f w') b' (g w') c' (congrArg Subtype.val hw')
  exact eq.2.1.symm.trans ((congrArg f (Subtype.ext (eq.1.trans eq'.1.symm))).trans eq'.2.1)

theorem Critical.excludes (hD : Unique D) {v : V} (h : Critical D v)
    {s : Finset V} (hs : Inside D s) {c : C} (hc : D v true c ∈ s) : False := by
  obtain ⟨t, ht, h'⟩ := h
  obtain ⟨c', hc'⟩ := h' v ht
  have hu : Inside D (s ∪ t) := by
    intro w hw
    rcases Finset.mem_union.mp hw with h₁ | h₂
    · obtain ⟨b,d,hd⟩ := hs _ h₁
      exact ⟨b,d,Finset.mem_union_left _ hd⟩
    · obtain ⟨d,hd⟩ := h' _ h₂
      exact ⟨false,d,Finset.mem_union_right _ hd⟩
  exact (by decide : true ≠ false) (hu.bits hD
    (Finset.mem_union_left _ hc) (Finset.mem_union_right _ hc'))

def moment (D : V → Bool → C → V) (s : Finset V) : ℤ := if Clear D s then 1 else 0

def Zeros (β : V → Bool) (s : Finset V) := ∀ v ∈ s, β v = false

/-- Linear identities on permitted choices hold for the zero-cylinder moments. -/
theorem valuation (hD : Unique D) {J : Type} [Fintype J] (s : J → Finset V) (a : J → ℤ)
    (hz : ∀ β, Permitted D β → (∑ j, if Zeros β (s j) then a j else 0) = 0) :
    ∑ j, a j * moment D (s j) = 0 := by
  let valid (w : Finset V → ℤ) :=
    (∀ t, ¬Clear D t → w t = 0) ∧ (∀ v, ¬Critical D v → ∀ t, w (insert v t) = w t)
  let fixed (w : Finset V → ℤ) (v : V) :=
    (∀ t, w (insert v t) = w t) ∨ (∀ t, w (insert v t) = 0)
  let total (w : Finset V → ℤ) := ∑ j, a j * w (s j)
  have split (N : Finset V) : ∀ w, valid w → total w ≠ 0 →
      ∃ u, valid u ∧ total u ≠ 0 ∧ ∀ v ∈ N, fixed u v := by
    induction N using Finset.induction_on with
    | empty => exact fun w hw ht => ⟨w,hw,ht, by simp⟩
    | @insert i N _ ih =>
      intro w hw ht
      obtain ⟨w,hw,ht,hf⟩ := ih w hw ht
      let l : Finset V → ℤ := fun t => w (insert i t)
      let r := w - l
      have hl : valid l := by
        constructor
        · intro t h
          exact hw.1 _ fun e => h fun T hT => e T (hT.trans (Finset.subset_insert _ _))
        · intro v h t
          dsimp [l]
          rw [Finset.insert_comm, hw.2 v h]
      have hr : valid r := by
        constructor
        · intro t h
          simp [r,hw.1 _ h,hl.1 _ h]
        · intro v h t
          simp only [r,Pi.sub_apply,hw.2 v h,hl.2 v h]
      by_cases z : total l = 0
      · have er : total r = total w - total l := by
          simp only [total,r,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
        refine ⟨r,hr,by rwa [er,z,sub_zero],?_⟩
        intro v h
        rcases Finset.mem_insert.mp h with rfl | h
        · right
          intro t
          simp [r,l]
        · rcases hf _ h with e | e
          · left
            intro t
            simp only [r,l,Pi.sub_apply,e,Finset.insert_comm i v]
          · right
            intro t
            simp only [r,l,Pi.sub_apply,e,Finset.insert_comm i v,sub_self]
      · refine ⟨l,hl,z,?_⟩
        intro v h
        rcases Finset.mem_insert.mp h with rfl | h
        · left
          intro t
          simp [l]
        · rcases hf _ h with e | e
          · left
            intro t
            simp only [l,Finset.insert_comm i v,e]
          · right
            intro t
            simp only [l,Finset.insert_comm i v,e]
  have vm : valid (moment D) := by
    constructor
    · intro t h
      simp [moment,h]
    · intro v h t
      have eq : Clear D (insert v t) ↔ Clear D t := by
        refine ⟨fun e T hT => e T (hT.trans (Finset.subset_insert _ _)),?_⟩
        intro e T hT hn hh
        exact e T (fun u hu => (Finset.mem_insert.mp (hT hu)).resolve_left
          fun eq => h ⟨T,eq ▸ hu,hh⟩) hn hh
      simp only [moment,eq]
  by_contra bad
  let N := Finset.univ.biUnion s
  obtain ⟨w,hw,ht,hf⟩ := split N _ vm bad
  let β := fun v => if ∀ t, w (insert v t) = w t then false else true
  have iff0 (v) : β v = false ↔ ∀ t, w (insert v t) = w t := by simp [β]
  have ok : Permitted D β := by
    intro t hn hh
    have z (v) (hv : v ∈ t) : β v = false := by
      cases e : β v with
      | false => rfl
      | true =>
        obtain ⟨c,hc⟩ := hh _ hv
        rw [e] at hc
        have n : ¬Critical D v := fun h => h.excludes hD (s := t)
          (fun w h' => ⟨β w,hh _ h'⟩) hc
        exact e.symm.trans ((iff0 v).mpr (hw.2 _ n))
    have constant (T : Finset V) (hT : T ⊆ t) (u : Finset V) : w (T ∪ u) = w u := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert v T _ ih =>
        rw [Finset.insert_union, (iff0 _).mp (z v (hT (Finset.mem_insert_self _ _)))]
        exact ih ((Finset.subset_insert _ _).trans hT)
    have zz (u) : w u = 0 := by
      rw [← constant t le_rfl u]
      refine hw.1 _ fun h => h t Finset.subset_union_left hn ?_
      intro v hv
      simpa only [z v hv] using hh v hv
    exact ht (by simp [total,zz])
  have ev (u : Finset V) (hu : u ⊆ N) :
      w u = if Zeros β u then w ∅ else 0 := by
    induction u using Finset.induction_on with
    | empty => simp [Zeros]
    | @insert i u _ ih =>
      by_cases b : β i = false
      · rw [(iff0 _).mp b, ih ((Finset.subset_insert _ _).trans hu)]
        by_cases d : Zeros β u
        · have e : Zeros β (insert i u) := by simpa [Zeros,b] using (show ∀ v ∈ u, β v = false from d)
          rw [ite_eq_left d, ite_eq_left e]
        · have e : ¬Zeros β (insert i u) := fun h => d (fun v hv => h v (Finset.mem_insert_of_mem hv))
          rw [ite_eq_right d, ite_eq_right e]
      · have z := (hf _ (hu (Finset.mem_insert_self _ _))).resolve_left (mt (iff0 i).mpr b)
        simp [z,Zeros,b]
  apply ht
  calc
    total w = (∑ j, if Zeros β (s j) then a j else 0) * w ∅ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [ev _ (Finset.subset_biUnion_of_mem s (Finset.mem_univ j))]
        split <;> simp
    _ = 0 := by rw [hz β ok,zero_mul]

end Paper5.Arrows
