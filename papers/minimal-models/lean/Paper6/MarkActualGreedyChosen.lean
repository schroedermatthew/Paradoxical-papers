import Paper6.MarkActualGreedyValid
import Paper6.BoardChosen

/-! # Common greedy marks and labels for the induction in §9.4 -/

noncomputable section
namespace Paper6.Greedy
open Classical Finset Filter Topology Paper5 Paper5.Reduction Paper5.Reduction.Shapes
open scoped Pointwise

variable {Γ B : Type} [Group Γ] [MulAction Γ B] [TopologicalSpace B]
  [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B] [ContinuousConstSMul Γ B]
  {S : Finset Γ} {D : Proper S} {hf : Paper1.IsFreeAction Γ B}
  {J K : ℕ → Shape Γ} {E F : ℕ → Set B} {n m i : ℕ}
  {P Q : Set (Mark Γ)} {b : B} {x : Γ}

open Board
variable {U : Format} {R : Rules Γ B U} {H : MarkSetup D R.readings}
  {w : ℕ → R.space} {t : ℕ → Test Γ B}

/-- The actual stage used for simultaneous repairs in Case I. Its marks
are definitionally the fixed greedy procedure. -/
def chosen (hf : Paper1.IsFreeAction Γ B) (hist : H.History J E w t n)
    (tr : EdgeValues.Transport H) : Chosen H J E w t n := by
  let lab : R.space → ℕ → Γ → Bits := fun y k v => y.val.2.1 k v
  let L := fun i => lab (w i)
  have hp : Paper6.Labels.Consistent J L n := by
    apply hist.labels lab
    · intro g y k v
      change y.val.2.1 k (g⁻¹⁻¹*v) = _
      rw [inv_inv]
    intro i A x y hy
    rw [tr.copy] at hy
    exact hy.1
  let M := Greedy.marks D hf J E n
  let zero : Bits := fun _ => false
  let c : B → Board.Labels Γ := fun b k v =>
    Paper6.Labels.read zero (Paper6.Labels.values J (M b) L n k v)
  have hr := hist.data.geo
  have good := marks_valid hf hr hist.data.lists
  have cl := marks_clopen hf hr hist.data.clopen
  have empty := marks_empty hf hr E
  have eq := marks_shift D hf J E n
  refine ⟨⟨ContinuousMap.id B,fun _ _ => rfl,M,cl,eq,fun b =>
    EdgeValues.valid_finite hist (good b).1 (good b).2.2.1 (empty b)⟩,fun _ => rfl,empty,
    fun b => (good b).2.1,fun b => (good b).2.2.1,fun b => (good b).2.2.2,
    ⟨c,continuous_pi fun k => continuous_pi (Paper6.Labels.continuous zero hr L M cl k)⟩,
    ?_,?_,?_⟩
  · intro g b
    funext k v
    change c (g • b) k v = c b k (g⁻¹*v)
    simpa [c] using Paper6.Labels.equivariant zero J L M eq n g b k (g⁻¹*v)
  · intro b i hi g hg k hk v hv
    exact Paper6.Labels.prescribed zero hr (good b).2.2.1 hp hk hi hg hv
  exact fun _ _ _ h => Paper6.Labels.unprotected zero L h

theorem chosen_marks (hf : Paper1.IsFreeAction Γ B) (hist : H.History J E w t n)
    (tr : EdgeValues.Transport H) :
    (chosen hf hist tr).mark = Greedy.marks D hf J E n := rfl

/-- Lower passes cannot insert or remove a center of higher scale. -/
theorem keep (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (J : ℕ → Shape Γ)
    (E : ℕ → Set B) (b : B) (P : Set (Mark Γ)) (le : m ≤ n) (v : Γ) :
    (v,n) ∈ descend D hf J E b m P ↔ (v,n) ∈ P := by
  induction m generalizing P with
  | zero => rfl
  | succ i ih =>
    rw [descend,ih _ (Nat.le_of_succ_le le)]
    exact or_iff_left (fun h => (Nat.ne_of_lt le) h.1.symm)

/-- Taking descendants does not create extra centers at the highest
installed scale. -/
theorem run_top (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J (n+1))
    (E : ℕ → Set B) (b : B) (hp : Bounded P (n+1)) (v : Γ) :
    v ∈ run D hf J E n b P n ↔ (v,n) ∈ P := by
  rw [← keep D hf J E b P (le_refl n) v]
  refine ⟨?_,member_desc⟩
  rintro ⟨p,h,e⟩
  have lt := bound_descend D hf J E b hp (Nat.le_succ _) p h
  rcases branch_mem.mp e with ⟨rfl,rfl⟩|⟨u,hu,rfl⟩
  · exact h
  exact ((Nat.le_of_lt_succ lt).not_gt (hr.inner p.2 lt u n hu).1).elim

/-- At the single insertion exactly the identity is marked at the top. -/
theorem single_top (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J (n+1))
    (E : ℕ → Set B) (b : B) : single D hf J E n b n = {1} := by
  ext v
  exact (run_top hf hr E b (bounded_single 1 n) v).trans (by simp)

/-- For simultaneous insertions the highest marks are exactly the
maximal separated set chosen before making the lower passes. -/
theorem marks_top (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J (n+1))
    (E : ℕ → Set B) (b : B) : Greedy.marks D hf J E (n+1) b n = top D hf J E n b := by
  ext v
  exact (run_top hf hr E b (bounded_top (top D hf J E n b) n) v).trans (by simp [add])

theorem single_hole_far (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J (n+1))
    (E : ℕ → Set B) (b : B) (far : spread D J n < D.d 1 x)
    (hi : i < n+1) {a : Γ} (hx : x ∈ hole J a i) :
    a ∈ single D hf J E n b i ↔ a ∈ Greedy.marks D hf J E n b i := by
  refine agree_run hf hr (bounded_single 1 n) (by simp [Bounded]) (x := x) ?_ E b a
    (hole_radius hr hi hx) i
  intro p dp
  exact iff_of_false (fun e => by
    obtain rfl := Set.mem_singleton_iff.mp e
    rw [D.symm] at dp
    exact far.not_ge dp) (by simp)

end Paper6.Greedy
