import Paper11.ClopenLists
import Paper3.PartialClopenLoads

/-!
# Paper 11: the clopen loads (Section 8.3)

For an entry `g_r` of the vector `g` the old edges carry the coordinate `r` of the last block of their vector. A terminal lacks the coordinate `z_r` of its deficit.
This load goes along the edge at the terminal and the map `α`, the first map between `R` and `J` carries `g_r - z_r`, and the identities between the copies of `S` and
of the layers carry `g_r`. All sums are `g_r`. Unit loads give the count `d`.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

/-! ### Loads form a monoid -/

section Loads

variable {I X : Type} {M : Sys I X}

theorem IsLoad.zero : IsLoad M 0 := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem IsLoad.add {f f' : I → X → ℕ} (h : IsLoad M f) (h' : IsLoad M f') : IsLoad M (f + f') :=
  ⟨fun i x hx => by change f i x + f' i x = 0; rw [h.off i x hx, h'.off i x hx],
    fun i x hx => by change f i _ + f' i _ = f i x + f' i x; rw [h.inv i x hx, h'.inv i x hx]⟩

theorem IsLoad.smul {f : I → X → ℕ} (h : IsLoad M f) (n : ℕ) : IsLoad M (n • f) :=
  ⟨fun i x hx => by change n • f i x = 0; rw [h.off i x hx, smul_zero], fun i x hx => by change n • f i _ = n • f i x; rw [h.inv i x hx]⟩

variable [Fintype I]

theorem Perfect.zero : Perfect M 0 0 := ⟨IsLoad.zero, fun _ => Finset.sum_eq_zero fun _ _ => rfl⟩

theorem Perfect.add {k k' : ℕ} {f f' : I → X → ℕ} (h : Perfect M k f) (h' : Perfect M k' f') : Perfect M (k + k') (f + f') :=
  ⟨h.toIsLoad.add h'.toIsLoad, fun x => by rw [← h.total x, ← h'.total x, ← Finset.sum_add_distrib]; rfl⟩

theorem Covers.zero (side : X → Bool) (s : Bool) : Covers M side s 0 0 := ⟨IsLoad.zero, fun _ _ => Nat.zero_le _, fun _ _ => (Finset.sum_eq_zero fun _ _ => rfl).le⟩

theorem Covers.add {side : X → Bool} {s : Bool} {k k' : ℕ} {f f' : I → X → ℕ} (h : Covers M side s k f) (h' : Covers M side s k' f') :
    Covers M side s (k + k') (f + f') := by
  have h1 : ∀ x, ∑ i, (f + f') i x = ∑ i, f i x + ∑ i, f' i x := fun x => by rw [← Finset.sum_add_distrib]; rfl
  exact ⟨h.toIsLoad.add h'.toIsLoad, fun x hx => by rw [h1]; exact add_le_add (h.source x hx) (h'.source x hx),
    fun x hx => by rw [h1]; exact add_le_add (h.target x hx) (h'.target x hx)⟩

end Loads

/-! ### The coordinates of the vectors on the unmarked trees -/

namespace Par

variable {p : Par} {i : Bool}

/-- The coordinate `b` of the vector on the edge of color `c` at the root. -/
def coord (b : ThreeIdx p.d p.d p.d) (c : (p.kind i).Col) (x : (p.kind i).T) : ℕ := coordLoadT p.three_le p.one_le b x (c : Fin (p.d + 1))

theorem coord_off (b : ThreeIdx p.d p.d p.d) {c : (p.kind i).Col} {x : (p.kind i).T} (hx : x ∉ Kind.act c) : coord b c x = 0 :=
  (coordLoadT_valid p.three_le p.one_le b).off x c hx

theorem coord_turn (b : ThreeIdx p.d p.d p.d) {c : (p.kind i).Col} {x : (p.kind i).T} (hx : x ∈ Kind.act c) :
    coord b c ((p.spec i).fullTurn c x) = coord b c x := (coordLoadT_valid p.three_le p.one_le b).symm x c hx

theorem coord_lc (b : ThreeIdx p.d p.d p.d) (c : (p.kind i).Col) : IsLocallyConstant (coord (p := p) (i := i) b c) :=
  (coordLoadT_lc p.three_le p.one_le b).comp fun f => f (c : Fin (p.d + 1))

theorem sum_coord (b : ThreeIdx p.d p.d p.d) (x : (p.kind i).T) : ∑ c, coord b c x = starVisSum (rootStar x) b :=
  sum_coordLoadT_eq_starVisSum p.three_le p.one_le b x

/-- At a nonterminal vertex the last blocks sum to `g`. -/
theorem sum_coord_g {x : (p.kind i).T} (hx : x ∉ (p.kind i).terminals) (r : Fin p.d) : ∑ c, coord (.inr (.inr r)) c x = p.g r := by
  have h1 : (level x).1 < 2 * p.m := lt_of_le_of_ne (Nat.le_of_lt_succ (level x).2) fun h => hx (mem_terminals.2 h)
  rw [sum_coord]
  exact ((rootStar_mem x).2.2.2.2.1 h1).1 r

/-- At a terminal the coordinates of the vectors and of the deficit sum to the coordinate of `g`. -/
theorem sum_coord_term {x : (p.kind i).T} (hx : x ∈ (p.kind i).terminals) (r : Fin p.d) :
    ∑ c, coord (.inr (.inr r)) c x + visBoxVal (termDeficit (rootStar x)) r = p.g r := by
  rw [sum_coord]
  have h1 : starVisSum (rootStar x) (.inr (.inr r)) ≤ p.g r := (rootStar_mem x).2.2.2.2.2 (mem_terminals.1 hx) (.inr (.inr r))
  exact Nat.add_sub_of_le h1

end Par

namespace Frame

variable {p : Par} (S : Frame p)

/-- The deficit of the cell of a vertex. -/
def deficit : S.Y → GBox p.g
  | ⟨.old _, q⟩ => (cellOf (Kind.forget q.1)).2
  | ⟨.xx _ _, z⟩ => (cellOf (Kind.forget z.1.1)).2
  | _ => fun _ => 0

theorem deficit_lc : IsLocallyConstant S.deficit := locallyConstant_sigma fun a => by
  match a with
  | .old i => exact ((locallyConstant_cellOf i).comp Prod.snd).comp_continuous (Kind.continuous_forget.comp continuous_fst)
  | .xx i _ => exact ((locallyConstant_cellOf i).comp Prod.snd).comp_continuous (Kind.continuous_forget.comp (continuous_subtypeVal.comp continuous_fst))
  | .ss _ => exact IsLocallyConstant.const _
  | .kk _ => exact IsLocallyConstant.const _

/-- A coordinate of the vector of an old edge, as a function on all vertices. -/
def oldCoord (b : ThreeIdx p.d p.d p.d) (i : Bool) (c : Fin (p.d + 1)) : S.Y → ℕ
  | ⟨.old j, q⟩ => if j = i then Par.coord (i := j) b c (Kind.forget q.1) else 0
  | _ => 0

theorem oldCoord_lc (b : ThreeIdx p.d p.d p.d) (i : Bool) (c : Fin (p.d + 1)) : IsLocallyConstant (S.oldCoord b i c) := locallyConstant_sigma fun a => by
  match a with
  | .old j =>
    by_cases h : j = i
    · have h1 := (Par.coord_lc (p := p) (i := j) b c).comp_continuous (Kind.continuous_forget.comp (continuous_fst (X := (p.kind j).H) (Y := S.B.P)))
      refine (congrArg _ (funext fun q => ?_)).mp h1
      exact (ite_eq_left h).symm
    · refine (congrArg _ (funext fun q => ?_)).mp (IsLocallyConstant.const (0 : ℕ))
      exact (ite_eq_right h).symm
  | .xx _ _ => exact IsLocallyConstant.const _
  | .ss _ => exact IsLocallyConstant.const _
  | .kk _ => exact IsLocallyConstant.const _

end Frame

end Paper11
