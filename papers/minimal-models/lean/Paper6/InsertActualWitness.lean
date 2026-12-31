import Paper6.InsertActualSetup

/-! # §§7.1, 9.3. A row of actual witnesses supplies the repair data

The copy of a witness at a translated center is read by moving backwards
along the group action. The recorded slot of a backwards traversal is
the forward slot of the same arrow. Incidence is fixed at the mark, so
the divergence and loop tests use exactly the edges in the witness.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Classical Finset Board Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {m ℓ : ℕ} {S : Finset Γ} (A : Graph Γ B m ℓ)
  (hs : ∀ s ∈ S, s⁻¹ ∈ S) (H : Subgroup Γ) (inc : ∀ s ∈ S, s ∈ H)
  (stay : ∀ x v i, v⁻¹ * A.endAt x v i ∈ H)
  (D : Proper (S ∪ A.T.image Inv.inv))
  {J : ℕ → Shape Γ} {g : Γ} {b z : B} {i k n : ℕ}

local notation "G" => A.network S hs H inc stay

theorem moved_hole (x : Γ) : x ∈ hole J g i ↔ g⁻¹*x ∈ (J i).B := by
  rw [mem_hole]
  constructor
  · rintro ⟨u,hu,rfl⟩
    simpa
  exact fun h => ⟨_,h,mul_inv_cancel_left _ _⟩

theorem moved_touch (e : Traversal Γ S m) :
    (G b).Touch J g i e ↔ (G (g⁻¹ • b)).src (move g⁻¹ e) ∈ (J i).B ∨
      (G (g⁻¹ • b)).dst (move g⁻¹ e) ∈ (J i).B := by
  rw [Network.Touch,A.src_move hs H inc stay,A.dst_move hs H inc stay,moved_hole,moved_hole]

theorem witness_touch (hz : g⁻¹ • b ∈ A.incidence D z (J i).B)
    (e : Traversal Γ S m) :
    (G b).Touch J g i e ↔ (G z).src (move g⁻¹ e) ∈ (J i).B ∨
      (G z).dst (move g⁻¹ e) ∈ (J i).B := by
  rw [A.moved_touch hs H inc stay]
  constructor
  · intro t
    obtain ⟨s,d⟩ := A.ends_incident hs H inc stay D hz _ t
    rwa [← s,← d]
  intro t
  obtain ⟨s,d⟩ := A.ends_incident hs H inc stay D (A.incidence_symm D hz) _ t
  rwa [← s,← d]

variable [ContinuousConstSMul Γ B] (C : ℕ → ℕ)

local notation "P" => A.rulesI hs H inc stay C
local notation "W" => A.copyI hs H inc stay C

theorem read_pattern {x y : (P).space} (hp : y ∈ (P).pattern i (J i).B x)
    (ki : k ≤ i) (e : Traversal Γ S m)
    (ht : (G x.val.1.1).src e ∈ (J i).B ∨ (G x.val.1.1).dst e ∈ (J i).B) :
    readI (y.val.2.2 k) e = readI (x.val.2.2 k) e := by
  rcases e with ⟨v,s⟩|⟨v,t,_|_⟩
  · exact congrArg Subtype.val (hp.2 k ki v (.inl s) ht)
  · exact congrArg Neg.neg (congrArg Subtype.val (hp.2 k ki v (.inr t) ht.symm))
  · exact congrArg Subtype.val (hp.2 k ki v (.inr t) ht)

variable {ws : ℕ → (A.rulesI hs H inc stay C).space}

theorem witness_valid (b : B) (ws : ℕ → (P).space) (k i : ℕ) (g : Γ) :
    (G b).valid (C k) (W ws k i g) := by
  intro e
  unfold copyI
  change _ ∧ readI ((ws i).val.2.2 k) (move g⁻¹ (flip S hs e)) = _
  rw [move_flip]
  exact ((ws i).property k).1 _

theorem witness_div (hz : g⁻¹ • b ∈ A.incidence D (ws i).val.1.1 (J i).B)
    {x : Γ} (hx : x ∈ hole J g i) (k : ℕ) :
    (G b).divergence (W ws k i g) x = (k:ℤ)+1 := by
  unfold copyI
  rw [A.moved_div hs H inc stay]
  have eq := A.out_incident hs H inc stay D hz ((moved_hole x).mp hx)
  unfold Network.divergence
  rw [eq]
  exact ((ws i).property k).2.2 _

theorem witness_loop (hz : g⁻¹ • b ∈ A.incidence D (ws i).val.1.1 (J i).B)
    (e : Traversal Γ S m) (ht : (G b).Touch J g i e)
    (he : (G b).src e = (G b).dst e) (k : ℕ) :
    W ws k i g e = 0 := by
  obtain ⟨s,d⟩ := A.ends_incident hs H inc stay D hz (move g⁻¹ e)
    ((A.moved_touch hs H inc stay e).mp ht)
  apply ((ws i).property k).2.1 (move g⁻¹ e)
  rw [← s,← d,A.src_move hs H inc stay,A.dst_move hs H inc stay,he]

theorem witness_listed {j : ℕ} {u : Γ}
    (hz : g⁻¹ • b ∈ A.incidence D (ws i).val.1.1 (J i).B)
    (hp : (u⁻¹*g)⁻¹ • ws j ∈ (P).pattern i (J i).B (ws i))
    (ki : k ≤ i) (e : Traversal Γ S m) (ht : (G b).Touch J g i e) :
    W ws k j u e = W ws k i g e := by
  have eq := A.read_pattern hs H inc stay C (J := J) hp ki (move g⁻¹ e)
    ((A.witness_touch hs H inc stay D hz e).mp ht)
  change readI ((u⁻¹*g)⁻¹ • (ws j).val.2.2 k) (move g⁻¹ e) = _ at eq
  rw [read_shift,inv_inv,move_mul,mul_inv_cancel_right] at eq
  exact eq

variable {h : ℕ} {big : 6 < m-ℓ}
  {room : ((S.card + m + ℓ : ℕ) : ℝ) - ((m-ℓ : ℕ) : ℝ) + 2 ≤ 2*h}
  {Y : ℕ → Set B} {M : ℕ → Set Γ} {t : ℕ → Test Γ B}

local notation "R" => A.setupI hs H inc stay D C big room

/-- The hypotheses on the inserted patterns follow from the actual
history. In particular the old witnesses at listed centers are reused. -/
theorem history_patterns (hist : (R).History J Y ws t n)
    (adm : ∀ i < n, M i ⊆ sites Γ Y b i) (k : ℕ) :
    (G b).Patterns J M n k (W ws k) (C k) ((k:ℤ)+1) ∧
    (∀ i, k ≤ i → i < n → ∀ g ∈ M i, ∀ e, (G b).Touch J g i e →
      (G b).src e = (G b).dst e → W ws k i g e = 0) ∧
    ∀ i < n, ∀ g ∈ M i, Incident (A.netCounts hs H inc stay D b) (hole J g i) h := by
  have hz (i) (hi : i < n) (g) (hg : g ∈ M i) :
      g⁻¹ • b ∈ A.incidence D (ws i).val.1.1 (J i).B :=
    ((hist.entry i hi).subset (adm i hi hg)).1
  refine ⟨⟨fun i _ _ g _ => A.witness_valid hs H inc stay C b ws k i g,
    fun i _ hi g hg x hx => A.witness_div hs H inc stay D C (ws := ws) (hz i hi g hg) hx k,
    ?_⟩,?_,?_⟩
  · intro i j ki hj u hu g lst e he
    have hi := (hist.data.geo.inner j hj _ _ lst).1.trans hj
    have hg : g ∈ sites Γ Y b i := by
      have hh := hist.data.lists.child j hj _ (adm j hj hu) _ _ lst
      simpa [sites,mul_smul] using hh
    exact A.witness_listed hs H inc stay D C (ws := ws)
      ((hist.entry i hi).subset hg).1 (hist.child hj lst).2 ki e he
  · exact fun i _ hi g hg e he eq =>
      A.witness_loop hs H inc stay D C (ws := ws) (hz i hi g hg) e he eq k
  exact fun i hi g hg => A.net_incident hs H inc stay D ((hist.entry i hi).incident _ (adm i hi hg))


/-- §9.3 for the multigraph and actual witnesses of §6. The input can
be restricted to the compact admissible domain of an insertion at 1. -/
theorem repairI [Countable Γ] {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    (hist : (R).History J Y ws t (n+1)) (one : Ambient S)
    (gen : H = Subgroup.closure (S : Set Γ))
    (hl : 1 < ((m-ℓ : ℕ) : ℝ) - 2*h) (cap : k+1 ≤ C k)
    (base : C(Z,B)) {N M : Z → ℕ → Set Γ} {F : Finset Γ} {p : ℕ}
    (prev : ∀ z, Separated D J (M z) n) (empty : ∀ z, M z n = ∅)
    (adm : ∀ z, ∀ i < n+1, N z i ⊆ sites Γ Y (base z) i)
    (hs' : ∀ z, Separated D J (N z) (n+1))
    (cl : ∀ i g, IsClopen {z | g ∈ N z i})
    (same : ∀ z, ∀ i < n+1, ∀ g ∉ F, g ∈ M z i ↔ g ∈ N z i)
    (f : C(Z,Traversal Γ S m → ℤ))
    (old : ∀ z, (G (base z)).Solution J (M z) n k (W ws k) (C k) ((k:ℤ)+1) (f z))
    (paths : ∀ z, (G (base z)).short (C k) (protectedAt J (M z) k n) (f z)
      (max 1 ((range n).sup fun i => (J i).B.card)) p) :
    let Q := fun z => protectedAt J (N z) k (n+1)
    ∃ u : Z → Traversal Γ S m → ℤ, Continuous u ∧
      (∀ z, (G (base z)).Solution J (N z) (n+1) k (W ws k) (C k) ((k:ℤ)+1) (u z)) ∧
      (∃ K : Finset Γ, F ⊆ K ∧ ∀ z, ∀ x ∉ K, (G (base z)).agree (protectedAt J (M z) k n)
        (Q z) (f z) (u z) x) ∧
      ∀ L : Finset (Γ × Γ), ∃ r, ∀ z, ∀ d ∈ L, d.1 ∉ Q z →
        d.2 ∈ (G (base z)).exterior (Q z) d.1 →
        Reach ((G (base z)).free (C k) (Q z) (u z)) r d.1 d.2 := by
  have inputs (z : Z) := A.history_patterns hs H inc stay D C hist (adm z) k
  exact Network.repair_marks hist.data.geo prev empty hs' cl same
    (fun z => A.length_le hs H inc stay D (base z)) (fun _ _ => rfl)
    (fun e => (A.tail_local S e).comp_continuous base.continuous)
    (fun x => (A.out_local S hs H inc stay x).comp_continuous base.continuous)
    (fun _ _ => rfl) (fun z => A.escapes S hs H inc stay (base z) (by omega))
    (fun z => A.oneEnd S hs H inc stay (base z) one gen)
    (fun z => A.net_expands hs H inc stay D (base z)) (fun z => (inputs z).2.2)
    hl (by omega) (by rw [abs_of_nonneg (by omega)]; omega) f.continuous old paths (fun z => (inputs z).1)
    (fun z => (inputs z).2.1)

end Paper6.Flow.Graph
