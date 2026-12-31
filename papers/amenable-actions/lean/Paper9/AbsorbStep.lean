import Paper9.AbsorbTree

/-! §6.2. The binary refinement step. The two subbases are in the
same later tower. They are disjoint even after saturation by the
current tower. -/

open Set Filter Topology
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] {R : X → X → Prop} {Y : Set X}
    {A : Exhaustion R}

def Stage.cell (a : Stage A) (u : Bits) := a.f u '' a.U

structure Refines (Y : Set X) (n : ℕ) (a b : Stage A) : Prop where
  next : n+1 ≤ b.k
  factor : ∃ d : Bool → X ≃ₜ X, (∀ i, MapsTo (d i) b.U a.U) ∧
    ∀ u z, b.f u z = a.f u (d (u n) z)
  miss : ∀ u, ∀ x ∈ b.cell u, x ∉ sat (A.T n) Y
  small : ∀ u, ∀ x ∈ b.cell u, ∀ y ∈ b.cell u, dist x y < 1 / ((n : ℝ) + 1)
  sep : ∀ u v, ∀ x ∈ b.cell u, ∀ y ∈ b.cell v, A.T n x y → u n = v n

lemma Refines.nest {a b : Stage A} {n} (h : Refines Y n a b) (u : Bits) :
    b.cell u ⊆ a.cell u := by
  obtain ⟨d,m,e⟩ := h.factor
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,m (u n) hx,(e u x).symm⟩

variable [CompactSpace X] [PerfectSpace X] [TotallyDisconnectedSpace X]

lemma branch (A : Exhaustion R) (hr : MinimalAF R) (k : ℕ) {V : Set X}
    (ho : IsOpen V) (ne : V.Nonempty) :
    ∃ (l : ℕ) (W : Set X) (d : Bool → X ≃ₜ X), k < l ∧ IsClopen W ∧ W.Nonempty ∧
      (∀ i, MapsTo (d i) W V) ∧ (∀ i z, A.T l z (d i z)) ∧
      ∀ i j, ∀ z ∈ W, ∀ w ∈ W, d i z = d j w → i = j := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,r,ny⟩ := other hr ho hx
  obtain ⟨m,hm⟩ := (A.union _ _).mp r
  obtain ⟨h,ex,moves⟩ := (A.tower m).moves _ _ hm
  obtain ⟨P,Q,op,oq,px,qy,dis⟩ := t2_separation ny.symm
  obtain ⟨W,cw,xw,sub⟩ := exists_isClopen_mem_of_isOpen
    ((ho.inter op).inter ((ho.inter oq).preimage h.continuous))
    (show x ∈ _ from ⟨⟨hx,px⟩,show h x ∈ V ∩ Q from ex.symm ▸ ⟨hy,qy⟩⟩)
  let d : Bool → X ≃ₜ X := fun i => if i then h else Homeomorph.refl _
  refine ⟨max (k+1) m,W,d,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),cw,⟨x,xw⟩,?_,?_,?_⟩
  · intro i z hz
    cases i
    · exact (sub hz).1.1
    · exact (sub hz).2.1
  · intro i z
    cases i
    · exact (A.tower _).equiv.refl _
    · exact A.mono (le_max_right _ _) (moves z)
  · intro i j z hz w hw e
    cases i <;> cases j
    · rfl
    · exact (Set.disjoint_left.mp dis (sub hz).1.2
        (show z ∈ Q from (show z = h w from e).symm ▸ (sub hw).2.2)).elim
    · exact (Set.disjoint_left.mp dis (sub hw).1.2
        (show w ∈ Q from (show h z = w from e) ▸ (sub hz).2.2)).elim
    · rfl

lemma next_stage (hr : MinimalAF R) (hy : IsClosed Y) (sp : Sparse R Y)
    (n : ℕ) (a : Stage A) (hn : n ≤ a.k) : ∃ b, Refines Y n a b := by
  have pos : (0 : ℝ) < 1 / ((n : ℝ)+1) := one_div_pos.mpr (add_pos_of_nonneg_of_pos
    (Nat.cast_nonneg _) one_pos)
  obtain ⟨V,ov,ne,sub,miss,sep,small⟩ := patch A hr hy sp a pos
  obtain ⟨l,W,d,lt,cw,nw,m,t,dis⟩ := branch A hr a.k ov ne
  let f (u : Bits) := (d (u n)).trans (a.f u)
  have fin : (range f).Finite := by
    apply ((finite_range d).prod a.fin |>.image (fun p => p.1.trans p.2)).subset
    rintro _ ⟨u,rfl⟩
    exact ⟨(d (u n),a.f u),⟨mem_range_self _,mem_range_self _⟩,rfl⟩
  let b : Stage A := ⟨l,W,cw,nw,f,fin,fun u z => (A.tower l).equiv.trans
    (t (u n) z) (A.mono lt.le (a.move u _))⟩
  let e := (A.tower a.k).equiv
  refine ⟨b,hn.trans_lt lt,⟨d,fun i _ h => sub (m i h),fun _ _ => rfl⟩,?_,?_,?_⟩
  · rintro u _ ⟨z,hz,rfl⟩ ⟨y,hy,r⟩
    exact miss _ (m (u n) hz) ⟨y,hy,e.trans (a.move u _) (A.mono hn r)⟩
  · rintro u _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    exact small u _ (m (u n) hz) _ (m (u n) hw)
  · rintro u v _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ r
    exact dis _ _ _ hz _ hw (sep _ (m (u n) hz) _ (m (v n) hw)
      (e.trans (a.move u _) (e.trans (A.mono hn r) (e.symm (a.move v _)))))

end Paper9.Absorb
