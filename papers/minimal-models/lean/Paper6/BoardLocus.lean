import Paper6.BoardIso
import Paper6.MarkActualLimit
import Paper6.MarkActualRegular

/-! # The exact locus of unique lifts and the exterior point (§§7.4–7.5) -/

noncomputable section
namespace Paper6.Board
open Classical Function Set Topology TopologicalSpace Paper5.Reduction Paper5.Reduction.Shapes

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  {F : Format} {P : Rules Γ B F} {J : ℕ → Shape Γ} {w : ℕ → P.space}
  {S : Finset Γ} {D : Proper S} {E : ℕ → Set B} {X : SubMulAction Γ P.space}
  {H : MarkSetup D P.readings} {t : ℕ → Test Γ B}

/-- If a particular site is unprotected, flip one digit of its label.
Even the projection retaining no rows can distinguish the two lifts. -/
theorem Limit.change_label (h : Limit D J E w X) (I : Rows) (r : marked X)
    (k : ℕ) (v : Γ) (hv : v ∉ covered J r.val k) :
    ∃ a b : model X I, forget X I a = r ∧ forget X I b = r ∧ a ≠ b := by
  obtain ⟨x,rfl⟩ := toMarked_onto X r
  let c : Labels Γ := fun j u i =>
    if (j,u,i) = (k,v,0) then !(x.val.val.2.1 j u i) else x.val.val.2.1 j u i
  have fixed (j u) (e : u ∈ covered J x.val.val.1 j) : c j u = x.val.val.2.1 j u := by
    funext i
    have ne : (j,u,i) ≠ (k,v,0) := by
      rintro q
      obtain ⟨rfl,rfl,rfl⟩ := (show j = k ∧ u = v ∧ i = 0 by simpa using q)
      exact hv e
    exact ite_eq_right ne
  obtain ⟨y,hy⟩ := h.put x c _ fixed (h.row x)
  refine ⟨project X I x,project X I y,rfl,Subtype.ext (congrArg Prod.fst hy),?_⟩
  intro e
  have a := ((project_eq X I x y).mp e).2.1
  rw [hy] at a
  have b := congrFun (congrFun (congrFun a k) v) 0
  simp [c] at b

/-- Every projection has exactly the same singleton-fiber locus. -/
theorem Limit.singleton (h : Limit D J E w X) (I : Rows) (r : marked X) :
    (∃! x, forget X I x = r) ↔ r ∈ ⋂ i, protectedSites J (M X) i := by
  constructor
  · rintro ⟨x,_,unique⟩
    refine mem_iInter.mpr fun ⟨k,v⟩ => ?_
    by_contra no
    obtain ⟨a,b,ha,hb,ne⟩ := h.change_label I r k v no
    exact ne ((unique a ha).trans (unique b hb).symm)
  intro all
  obtain ⟨x,rfl⟩ := toMarked_onto X r
  refine ⟨project X I x,rfl,?_⟩
  intro y e
  obtain ⟨z,rfl⟩ := onto X I y
  have b : z.val.val.1 = x.val.val.1 := congrArg Subtype.val e
  have full (k v) : v ∈ covered J x.val.val.1 k := mem_iInter.mp all (k,v)
  refine (project_eq X I z x).mpr ⟨b,?_,?_⟩
  · funext k v
    obtain ⟨_,i,hk,_,g,hg,hv⟩ := mem_iUnion.mp (full k v)
    obtain ⟨u,hu,rfl⟩ := (mem_hole _ _ _ _).mp hv
    exact (h.prescribed z k i hk g (by rw [b]; exact hg) u hu).trans
      (h.prescribed x k i hk g hg u hu).symm
  intro k _
  funext v s
  have p := h.row z (ix k)
  rw [b] at p
  exact fits_agree p (h.row x _) (forced_of_covered (full _ _) s)

/-- Every point of the marked image has the required histories. -/
theorem Limit.valid (h : Limit D J E w X) (hist : ∀ n, H.History J E w t n)
    (r : marked X) : EdgeValues.Valid H J E w t r.val.1 (M X r) := by
  obtain ⟨x,rfl⟩ := toMarked_onto X r
  exact EdgeValues.valid_limit hist (fun i g hg =>
    ((h.atStage x (i+1)).1 i (Nat.lt_succ_self _) g hg).1)
    (fun n => (h.atStage x n).2.2.1)

theorem Limit.fits_of_fill (h : Limit D J E w X) (hist : ∀ n, H.History J E w t n)
    (tr : EdgeValues.Transport H) (r : marked X) (k : ℕ) {f : Track Γ (Ltr F k)}
    (fill : EdgeValues.Fills P J r.val.1 (M X r) k (EdgeValues.initial J w (M X r) k) f) :
    fits P J w r.val k f := by
  let d := h.valid hist r
  refine ⟨fill.1,fun i hi g hg v s hs =>
    (fill.2 _ _ ?_).trans (d.copy tr hi hg v s hs)⟩
  have a := d.transfer_slot tr (x := g*v) (s := s) (g := g) (i := i)
    ⟨hi,hg,by rwa [inv_mul_cancel_left]⟩
  exact a.imp (fun hv => mem_iUnion.mpr ⟨i+1,i,hi,Nat.lt_succ_self _,g,hg,hv⟩)
    (fun hv => mem_iUnion.mpr ⟨i+1,i,hi,Nat.lt_succ_self _,g,hg,hv⟩)

def Moves (H : MarkSetup D P.readings) : Prop :=
  ∀ (g : Γ) b x y, (H.G b).mult x y = (H.G (g • b)).mult (g*x) (g*y)

theorem moved_incident (mv : Moves H) (b : B) {g : Γ} {i : ℕ}
    (e : Incident (H.G (g⁻¹ • b)) (J i).B H.h) :
    Incident (H.G b) (hole J g i) H.h := by
  intro x hx
  have out : g⁻¹*x ∉ (J i).B := fun hx' =>
    hx ((mem_hole J _ _ _).mpr ⟨_,hx',mul_inv_cancel_left _ _⟩)
  refine le_trans ?_ (e _ out)
  rw [EdgeCounts.into_finset,EdgeCounts.into_finset]
  apply le_of_eq
  unfold hole copySet
  rw [Finset.sum_image (mul_right_injective g).injOn]
  apply Finset.sum_congr rfl
  intro v _
  simpa using mv g⁻¹ b x (g*v)

theorem holes (mv : Moves H) {n : ℕ} (hist : H.History J E w t n)
    {b : B} {N : ℕ → Set Γ} (adm : ∀ i < n, N i ⊆ sites Γ E b i) :
    ∀ i < n, ∀ g ∈ N i, Incident (H.G b) (hole J g i) H.h :=
  fun i hi _ hg => moved_incident mv _ ((hist.entry i hi).incident _ (adm i hi hg))

theorem Limit.incident (h : Limit D J E w X) (hist : ∀ n, H.History J E w t n)
    (mv : Moves H) (r : marked X) (k : ℕ) :
    Incident (H.G r.val.1) (covered J r.val k) H.h :=
  ((h.valid hist r).incident mv k).2

/-- One limit point simultaneously leaves the identity free for every family. -/
theorem exterior [CompactSpace B] (mv : Moves H) (hist : ∀ n, H.History J E w t n)
    {Y : ℕ → SubMulAction Γ P.space} (stage : ∀ n, (Y n : Set P.space) = H.stage J E w n)
    (cl : ∀ n, IsClosed (Y n : Set P.space)) (dec : ∀ n, (Y (n+1) : Set P.space) ⊆ Y n)
    (lim : (X : Set P.space) = ⋂ n, (Y n : Set P.space)) [Nonempty X] :
    ∃ x : X, ∀ k, 1 ∉ covered J x.val.val.1 k := by
  obtain ⟨a⟩ := ‹Nonempty X›
  have ne (n) : (Y n : Set P.space).Nonempty :=
    ⟨a.val,mem_iInter.mp (by rw [← lim]; exact a.property) n⟩
  obtain ⟨y,hy,ext⟩ := common_exterior (J := J) cl dec ne P.readings.mark
    (fun i v => (P.cm i v).isOpen) P.eq_mark (by
      intro n z hz
      have hn : z ∈ H.stage J E w n := by rw [← stage]; exact hz
      exact outside (H.G _) (hist n).data.geo hn.2.2.1 (lt_trans (by norm_num) H.hη)
        (H.he _) (holes mv (hist n) fun i hi g hg => (hn.1 i hi g hg).1))
  rw [← lim] at hy
  exact ⟨⟨y,hy⟩,ext⟩

end Paper6.Board
