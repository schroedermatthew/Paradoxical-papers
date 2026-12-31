import Paper6.InsertActualRepair
import Paper6.FlowGeometry
import Paper6.MarkIncidence

/-! # §§5.2, 7.1 and 9.3. Transporting a witness through (E2)

Translating a traversal keeps the label and its direction. At an
admissible center, the entire outgoing list of each point of the
shape agrees with the witness, including incoming arrows traversed
backwards. The incident counts therefore transport with the pattern.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {m ℓ : ℕ} {S : Finset Γ} (A : Graph Γ B m ℓ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H)
  (D : Proper (S ∪ A.T.image Inv.inv))

/-- Move a traversal without losing the arrow label or orientation bit. -/
def move (g : Γ) : Traversal Γ S m → Traversal Γ S m
  | .inl (v,s) => .inl (g*v,s)
  | .inr (v,i,b) => .inr (g*v,i,b)

@[simp] theorem move_mul (g h : Γ) (e : Traversal Γ S m) :
    move g (move h e) = move (g*h) e := by
  rcases e with ⟨v,s⟩|⟨v,i,b⟩ <;> simp [move,mul_assoc]

@[simp] theorem move_one (e : Traversal Γ S m) : move 1 e = e := by
  rcases e with ⟨v,s⟩|⟨v,i,b⟩ <;> simp [move]

theorem move_flip (g : Γ) (e : Traversal Γ S m) :
    move g (flip S hs e) = flip S hs (move g e) := by
  rcases e with ⟨v,s⟩|⟨v,i,b⟩ <;> simp [move,flip,mul_assoc]

local notation "G" => A.network S hs H inc stay

theorem src_move (g : Γ) (b : B) (e : Traversal Γ S m) :
    (G (g • b)).src (move g e) = g * (G b).src e := by
  rcases e with ⟨v,s⟩|⟨v,i,_|_⟩
  · rfl
  · exact A.equivariant g b v i
  · rfl

theorem dst_move (g : Γ) (b : B) (e : Traversal Γ S m) :
    (G (g • b)).dst (move g e) = g * (G b).dst e := by
  change (G (g • b)).src (flip S hs (move g e)) = _
  rw [← move_flip,A.src_move hs H inc stay]
  rfl

theorem moved_div (g : Γ) (b : B) (f : Traversal Γ S m → ℤ) (x : Γ) :
    (G b).divergence (fun e => f (move g e)) x =
      (G (g • b)).divergence f (g*x) := by
  refine sum_nbij' (move g) (move g⁻¹) ?_ ?_ (by simp) (by simp) (fun _ _ => rfl)
  · intro e h
    rwa [(G _).mem,A.src_move hs H inc stay,mul_right_inj,← (G _).mem]
  intro e h
  have r := A.src_move hs H inc stay g⁻¹ (g • b) e
  rw [inv_smul_smul,((G _).mem _ _).mp h,inv_mul_cancel_left] at r
  exact ((G _).mem _ _).mpr r

theorem length_le (b : B) (e : Traversal Γ S m) :
    D.d ((G b).src e) ((G b).dst e) ≤ 1 :=
  (A.distance S hs H inc stay b D).edge _ _ ⟨e,rfl,rfl⟩

/-- In the one-neighborhood of a point of the shape, the sources of
backwards traversals are determined by the frozen arrow labels. -/
theorem src_incident {b z : B} {U : Finset Γ} (hz : z ∈ A.incidence D b U)
    {x : Γ} (hx : x ∈ U) (e : Traversal Γ S m)
    (near : D.d x ((G z).dst e) ≤ 1) :
    (G z).src e = (G b).src e := by
  rcases e with ⟨v,s⟩|⟨v,i,_|_⟩
  · rfl
  · exact A.incident_arrow D b U hz hx near i
  · rfl

theorem ends_incident {b z : B} {U : Finset Γ} (hz : z ∈ A.incidence D b U)
    (e : Traversal Γ S m) (touch : (G z).src e ∈ U ∨ (G z).dst e ∈ U) :
    (G z).src e = (G b).src e ∧ (G z).dst e = (G b).dst e := by
  have le := A.length_le hs H inc stay D z e
  obtain ⟨x,hx,da,db⟩ : ∃ x ∈ U, D.d x ((G z).src e) ≤ 1 ∧ D.d x ((G z).dst e) ≤ 1 := by
    rcases touch with h|h
    · exact ⟨_,h,by rw [D.self]; omega,le⟩
    exact ⟨_,h,(D.symm _ _).trans_le le,by rw [D.self]; omega⟩
  exact ⟨A.src_incident hs H inc stay D hz hx e db,
    A.src_incident hs H inc stay D hz hx ((G z).rev e) (by rwa [(G z).reverse])⟩

theorem incidence_symm {b z : B} {U : Finset Γ} (hz : z ∈ A.incidence D b U) :
    b ∈ A.incidence D z U :=
  Set.mem_iInter₂.mpr fun x hx => Set.mem_iInter₂.mpr fun v hv => Set.mem_iInter.mpr fun i =>
    Eq.symm (Set.mem_iInter.mp (Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hz x hx) v hv) i)

theorem out_incident {b z : B} {U : Finset Γ} (hz : z ∈ A.incidence D b U)
    {x : Γ} (hx : x ∈ U) : (G z).out x = (G b).out x := by
  ext e
  rw [(G z).mem,(G b).mem]
  constructor
  · intro h
    exact (A.ends_incident hs H inc stay D hz e (.inl (by rwa [h]))).1.symm.trans h
  intro h
  exact (A.ends_incident hs H inc stay D (A.incidence_symm D hz) e
    (.inl (by rwa [h]))).1.symm.trans h

def netCounts (b : B) := (G b).counts (A.length_le hs H inc stay D b)

theorem net_agree (b : B) (U : Finset Γ) (z : B) (hz : z ∈ A.incidence D b U)
    (v x : Γ) (hx : x ∈ U) :
    (A.netCounts hs H inc stay D z).mult v x = (A.netCounts hs H inc stay D b).mult v x := by
  rw [(A.netCounts _ _ _ _ _ z).symm,(A.netCounts _ _ _ _ _ b).symm]
  have eq : ((G z).out x).filter (fun e => (G z).dst e = v) =
      ((G b).out x).filter (fun e => (G b).dst e = v) := by
    rw [← A.out_incident hs H inc stay D hz hx]
    exact filter_congr fun e he => by
      rw [(A.ends_incident hs H inc stay D hz e (.inl (by rwa [((G _).mem _ _).mp he]))).2]
  simp only [netCounts,Network.counts,eq]

theorem counts_move (g : Γ) (b : B) (v x : Γ) :
    (A.netCounts hs H inc stay D b).mult v x =
      (A.netCounts hs H inc stay D (g • b)).mult (g*v) (g*x) := by
  by_cases h : v = x
  · subst v
    rw [EdgeCounts.loop,EdgeCounts.loop]
  simp only [netCounts,Network.counts,h,mul_right_inj,ite_false]
  refine card_nbij' (move g) (move g⁻¹) ?_ ?_ (fun _ _ => by simp) (fun _ _ => by simp)
  · intro e he
    simpa only [mem_coe,mem_filter,(G _).mem,A.src_move hs H inc stay,A.dst_move hs H inc stay,
      mul_right_inj] using he
  intro e he
  obtain ⟨s,d⟩ := mem_filter.mp he
  have u := A.src_move hs H inc stay g⁻¹ (g • b) e
  have t := A.dst_move hs H inc stay g⁻¹ (g • b) e
  rw [inv_smul_smul,((G _).mem _ _).mp s,inv_mul_cancel_left] at u
  rw [inv_smul_smul,d,inv_mul_cancel_left] at t
  exact mem_filter.mpr ⟨((G _).mem _ _).mpr u,t⟩

/-- Translate (E1) to every admissible center before applying (14). -/
theorem net_incident {J : ℕ → Shape Γ} {i h : ℕ} {b : B} {g : Γ}
    (hc : Incident (A.netCounts hs H inc stay D (g⁻¹ • b)) (J i).B h) :
    Incident (A.netCounts hs H inc stay D b) (hole J g i) h := by
  intro x hx
  have h' : g⁻¹*x ∉ (J i).B := fun e =>
    hx ((mem_hole J _ _ _).mpr ⟨_,e,mul_inv_cancel_left _ _⟩)
  apply le_trans _ (hc _ h')
  rw [EdgeCounts.into_finset,EdgeCounts.into_finset]
  apply le_of_eq
  refine sum_nbij' (g⁻¹ * ·) (g * ·) ?_ ?_ (by simp) (by simp) ?_
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := (mem_hole J _ _ _).mp hv
    simpa
  · exact fun u hu => (mem_hole J _ _ _).mpr ⟨u,hu,rfl⟩
  exact fun _ _ => A.counts_move hs H inc stay D _ _ _ _

end Paper6.Flow.Graph
