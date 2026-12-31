import RandomFinitePartitions.Average
import RandomFinitePartitions.Graph

/-! # §3. Finite optima for rows and Property A -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Fixed
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}

def opt (A : ℝ → Prop) := sInf {t | A t}

def values (C : Set X → ℝ → Prop) :=
  {t : ℝ | ∃ Y : Set X, Y.Finite ∧ Y.Nonempty ∧ opt (C Y) = t}

theorem below {A : ℝ → Prop} (pos : ∀ t, A t → 0 ≤ t) {t : ℝ} (h : A t) :
    opt A ≤ t := csInf_le ⟨0,fun t => pos t⟩ h

theorem nonneg {A : ℝ → Prop} (pos : ∀ t, A t → 0 ≤ t) {t : ℝ} (h : A t) :
    0 ≤ opt A := le_csInf ⟨_,h⟩ fun t => pos t

theorem opt_mono {A B : ℝ → Prop} (pos : ∀ t, B t → 0 ≤ t)
    (ex : ∃ t, A t) (imp : ∀ t, A t → B t) : opt B ≤ opt A :=
  le_csInf ex fun _ ht => below pos (imp _ ht)

omit [MeasurableSpace X] in
/-- The comparison in (7) needs approximate solutions only. -/
theorem comparison [Nonempty X] {A : ℝ → Prop} {C : Set X → ℝ → Prop}
    (pos : ∀ Y t, C Y t → 0 ≤ t) (ex : ∃ t, A t)
    (res : ∀ Y t, A t → C Y t) (mono : ∀ Y t u, t ≤ u → C Y t → C Y u)
    (lift : ∀ t, 0 ≤ t → (∀ Y : Set X, Y.Finite → Y.Nonempty → C Y t) →
      ∀ ε : ℝ, 0 < ε → A (t+ε)) :
    opt A = sSup (values C) := by
  have a (Y) : opt (C Y) ≤ opt A := opt_mono (pos Y) ex (res Y)
  have up : ∀ y ∈ values C, y ≤ opt A := by
    rintro y ⟨Y,_,_,rfl⟩
    exact a Y
  obtain ⟨u,hu⟩ := ex
  let x : X := Classical.arbitrary X
  have m : opt (C {x}) ∈ values C := ⟨_,finite_singleton x,singleton_nonempty x,rfl⟩
  have l (y) (hy : y ∈ values C) : y ≤ sSup (values C) := le_csSup ⟨_,up⟩ hy
  have p : 0 ≤ sSup (values C) :=
    (nonneg (pos _) (res _ _ hu)).trans (l _ m)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hp => ?_) (csSup_le ⟨_,m⟩ up)
  have h (Y : Set X) (f : Y.Finite) (e : Y.Nonempty) :
      C Y (sSup (values C) + ε/2) := by
    have z : opt (C Y) < sSup (values C) + ε/2 :=
      (l _ ⟨Y,f,e,rfl⟩).trans_lt (lt_add_of_pos_right _ (half_pos hp))
    obtain ⟨v,hv,lt⟩ := exists_lt_of_csInf_lt (s := {t | C Y t}) ⟨_,res _ _ hu⟩ z
    exact mono Y _ _ lt.le hv
  rw [show sSup (values C) + ε = sSup (values C) + ε/2 + ε/2 by ring]
  exact below (fun t ht => pos univ _ (res univ t ht))
    (lift _ (by linarith) h _ (half_pos hp))

variable (B : Geometry E) (r S : ℕ)

theorem dirac [MeasurableEq X] : BorelRows B r S 2 := by
  let p : Kernel E := {
    p := fun x z => if z = x then 1 else 0
    test := Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst)
      measurable_const measurable_const
    pos := fun _ _ => ite_nonneg zero_le_one le_rfl
    total := fun x => by simpa using (hasSum_ite_eq x (1:ℝ))
    sub := fun x z n => ite_eq_right fun (h : z = x) => n (h.symm ▸ E.refl x) }
  have row (x : X) : Row B S x (p.p x) := by
    refine ⟨p.pos x,?_,(p.total x).tsum_eq⟩
    intro z h
    exact ite_eq_right fun (e : z = x) => h (e.symm ▸ B.self S x)
  exact ⟨by norm_num,p,fun x => (row x).2.1,fun x y _ => (row x).dist_bound (row y)⟩

theorem restrict (Y : Set X) (t : ℝ) (h : BorelRows B r S t) : Rows B r S Y t := by
  obtain ⟨l,p,s,b⟩ := h
  exact ⟨l,p.p,fun x _ => ⟨p.pos x,s x,(p.total x).tsum_eq⟩,fun x _ y _ => b x y⟩


variable [StandardBorelSpace X] [Nonempty X]

/-- Theorem B, first line, under precisely the auxiliary-partition condition. -/
theorem theoremB_rows (hr : 0 < r) (h : PairEstimates B) :
    opt (BorelRows B r S) = opt (Rows B r S univ) ∧
      opt (Rows B r S univ) = sSup (values (Rows B r S)) := by
  have first : opt (BorelRows B r S) = sSup (values (Rows B r S)) := by
    apply comparison (fun _ _ p => p.1) ⟨_,dirac B r S⟩ (restrict B r S)
    · rintro Y t u l ⟨a,p,row,e⟩
      exact ⟨a.trans l,p,row,fun x i y j w => (e x i y j w).trans l⟩
    intro t pos loc ε ep
    obtain ⟨a,J,sep⟩ := h r hr _ (half_pos ep)
    simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using
      average pos (half_pos ep) loc J a.μ sep
  have lo : opt (Rows B r S univ) ≤ opt (BorelRows B r S) :=
    opt_mono (fun _ h => h.1) ⟨_,dirac B r S⟩ (restrict B r S univ)
  have upper (Y : Set X) : opt (Rows B r S Y) ≤ opt (Rows B r S univ) := by
    apply opt_mono (fun _ h => h.1) ⟨_,restrict B r S univ _ (dirac B r S)⟩
    rintro t ⟨pos,p,row,e⟩
    exact ⟨pos,p,fun x _ => row x trivial,fun x _ y _ => e x trivial y trivial⟩
  have hi : sSup (values (Rows B r S)) ≤ opt (Rows B r S univ) := by
    let x : X := Classical.arbitrary X
    refine csSup_le ⟨_,{x},finite_singleton _,singleton_nonempty _,rfl⟩ ?_
    rintro _ ⟨Y,_,_,rfl⟩
    exact upper Y
  have eq := le_antisymm (first.le.trans hi) lo
  exact ⟨eq,eq.symm.trans first⟩

def PropertyA := ∀ ε : ℝ, 0 < ε → ∃ S t, t < ε ∧ Rows B 1 S univ t
def UniformAmenable := ∀ ε : ℝ, 0 < ε → ∃ S t, t < ε ∧ BorelRows B 1 S t

theorem corollary2 {R : X → X → Prop} (g : GraphBalls B R) (s : Sampling B) :
    UniformAmenable B ↔ StrictEdges E R ∧ PropertyA B := by
  constructor
  · intro h
    constructor
    · intro ε e
      obtain ⟨S,t,l,_,p,_,w⟩ := h ε e
      exact ⟨p,fun x y a => (w x y (g.edge x y a)).trans_lt l⟩
    · intro ε e
      obtain ⟨S,t,l,w⟩ := h ε e
      exact ⟨S,t,l,restrict B _ _ _ _ w⟩
  · rintro ⟨strict,prop⟩ ε e
    obtain ⟨S,t,l,row⟩ := prop ε e
    have eq := (theoremB_rows B 1 S (by decide) (theoremA_12 s ((strict_iff g).mp strict))).1
    have lt : opt (BorelRows B 1 S) < ε :=
      eq.trans_lt ((below (fun _ p => p.1) row).trans_lt l)
    obtain ⟨u,b,a⟩ := exists_lt_of_csInf_lt (s := {t | BorelRows B 1 S t})
      ⟨_,dirac B 1 S⟩ lt
    exact ⟨S,u,a,b⟩

#print axioms theoremB_rows
#print axioms corollary2

end RandomFinitePartitions.Fixed
