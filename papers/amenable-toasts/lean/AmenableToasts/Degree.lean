import AmenableToasts.Actions
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.SetTheory.Cardinal.Free

/-! # Uniformly Borel amenable graphs of bounded degree

The edges of a Borel graph of bounded degree come from finitely many Borel involutions. So they come
from a Borel action of a free group with finitely many generators. If the graph is uniformly Borel
amenable, then so is this action, and Theorem 2 applies. Elek and Timár reduce graphs to actions in
a similar way. -/

set_option autoImplicit false
noncomputable section
namespace AmenableToasts
open scoped Classical Pointwise
open FOne (Adj)

variable {X : Type*}

/-! ### Borel functions that list the neighbors -/

section Neighbors
variable [MeasurableSpace X] [StandardBorelSpace X]

/-- A Borel relation that relates every point to at most `d` points is covered by `d` Borel
functions. On the set of points with the largest possible number of neighbors the increasing list of
the neighbors is a Borel function, because a Borel set has a Borel image under an injective Borel
map. Then we go on with the other points. -/
theorem neighbors (d : ℕ) : ∀ R : X → X → Prop, MeasurableSet {t : X × X | R t.1 t.2} →
    (∀ x, {y | R x y}.encard ≤ d) → ∃ e : Fin d → X → X, (∀ i, Measurable (e i)) ∧
      (∀ i x, e i x = x ∨ R x (e i x)) ∧ ∀ x y, R x y → ∃ i, e i x = y := by
  obtain ⟨r,hr⟩ := MeasureTheory.exists_measurableEmbedding_real X
  induction d with
  | zero =>
    intro R _ h
    refine ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun x y hy => ?_⟩
    have e : {y | R x y} = ∅ := Set.encard_eq_zero.mp (nonpos_iff_eq_zero.mp (h x))
    exact (Set.notMem_empty y (e ▸ hy)).elim
  | succ d ih =>
    intro R hR h
    have fin (x : X) : {y | R x y}.Finite := Set.finite_of_encard_le_coe (h x)
    -- the increasing lists of `d+1` neighbors
    let A : Set (X × (Fin (d+1) → X)) :=
      {t | (∀ i, R t.1 (t.2 i)) ∧ StrictMono fun i => r (t.2 i)}
    have ev (i : Fin (d+1)) : Measurable fun t : X × (Fin (d+1) → X) => t.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    have hA : MeasurableSet A := by
      have e : A = (⋂ i, {t | R t.1 (t.2 i)}) ∩
          ⋂ (i) (j) (_ : i < j), {t | r (t.2 i) < r (t.2 j)} := by
        ext t
        simp only [A,StrictMono,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
      rw [e]
      exact (MeasurableSet.iInter fun i => (measurable_fst.prodMk (ev i)) hR).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_lt (hr.measurable.comp (ev i)) (hr.measurable.comp (ev j)))
    have range {x : X} {v : Fin (d+1) → X} (hv : (x,v) ∈ A) : Set.range v = {y | R x y} := by
      refine (Set.finite_range v).eq_of_subset_of_encard_le (Set.range_subset_iff.mpr hv.1) ?_
      have inj : Function.Injective v := fun i j e => hv.2.injective (congrArg r e)
      rw [← Set.image_univ,inj.encard_image,Set.encard_univ,ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]
      exact h x
    have inj : Set.InjOn Prod.fst A := by
      rintro ⟨x,v⟩ hv ⟨y,w⟩ hw (e : x = y)
      subst e
      have same : (fun i => r (v i)) = fun i => r (w i) := by
        refine (hv.2.range_inj hw.2).mp ?_
        rw [Set.range_comp' r v,Set.range_comp' r w,range hv,range hw]
      exact Prod.ext rfl (funext fun i => hr.injective (congrFun same i))
    have image {C : Set (X × (Fin (d+1) → X))} (hC : MeasurableSet C) (sub : C ⊆ A) :
        MeasurableSet (Prod.fst '' C) :=
      hC.image_of_measurable_injOn measurable_fst (inj.mono sub)
    let B := Prod.fst '' A
    have hB : MeasurableSet B := image hA subset_rfl
    -- every other point has at most `d` neighbors
    have few (x : X) (hx : x ∉ B) : {y | R x y}.encard ≤ d := by
      by_contra no
      have card : (fin x).toFinset.card = d+1 := by
        have up := h x
        rw [(fin x).encard_eq_coe_toFinset_card] at up no
        have a : (fin x).toFinset.card ≤ d+1 := by exact_mod_cast up
        have b : ¬ (fin x).toFinset.card ≤ d := fun k => no (by exact_mod_cast k)
        omega
      have card' : ((fin x).toFinset.image r).card = d+1 := by
        rw [Finset.card_image_of_injective _ hr.injective,card]
      have mem (i : Fin (d+1)) := Finset.mem_image.mp
        (Finset.orderEmbOfFin_mem ((fin x).toFinset.image r) card' i)
      choose v hv e using mem
      refine hx ⟨(x,v),⟨fun i => (fin x).mem_toFinset.mp (hv i),?_⟩,rfl⟩
      change StrictMono fun i => r (v i)
      rw [show (fun i => r (v i)) = _ from funext e]
      exact (Finset.orderEmbOfFin _ card').strictMono
    obtain ⟨e,he,es,ee⟩ := ih (fun x y => R x y ∧ x ∉ B) (hR.inter (measurable_fst hB.compl))
      fun x => by
        by_cases hx : x ∈ B
        · rw [show {y | R x y ∧ x ∉ B} = ∅ from Set.eq_empty_of_forall_notMem fun y k => k.2 hx,
            Set.encard_empty]
          exact zero_le
        · exact (Set.encard_le_encard (show {y | R x y ∧ x ∉ B} ⊆ {y | R x y} from
            fun y k => k.1)).trans (few x hx)
    let f (i : Fin (d+1)) (x : X) : X := if hx : x ∈ B then hx.choose.2 i else
      Fin.lastCases (motive := fun _ => X) x (fun j => e j x) i
    have on {x : X} {v : Fin (d+1) → X} (hv : (x,v) ∈ A) (i : Fin (d+1)) : f i x = v i := by
      have hx : x ∈ B := ⟨_,hv,rfl⟩
      have := inj hx.choose_spec.1 hv hx.choose_spec.2
      simp only [f,dif_pos hx,this]
    have off {x : X} (hx : x ∉ B) (i : Fin (d+1)) :
        f i x = Fin.lastCases (motive := fun _ => X) x (fun j => e j x) i := dif_neg hx
    have last (i : Fin (d+1)) :
        Measurable fun x => Fin.lastCases (motive := fun _ => X) x (fun j => e j x) i := by
      induction i using Fin.lastCases with
      | last => simpa using measurable_id'
      | cast j => simpa using he j
    refine ⟨f,fun i S hS => ?_,fun i x => ?_,fun x y hy => ?_⟩
    · have e : f i ⁻¹' S = Prod.fst '' (A ∩ {t | t.2 i ∈ S}) ∪
          Bᶜ ∩ (fun x => Fin.lastCases (motive := fun _ => X) x (fun j => e j x) i) ⁻¹' S := by
        ext x
        by_cases hx : x ∈ B
        · obtain ⟨⟨_,v⟩,hv,rfl⟩ := hx
          constructor
          · intro k
            exact Or.inl ⟨_,⟨hv,by rw [Set.mem_preimage,on hv] at k; exact k⟩,rfl⟩
          · rintro (⟨⟨_,w⟩,⟨hw,k⟩,rfl⟩|k)
            · rw [Set.mem_preimage,on hw]
              exact k
            · exact (k.1 ⟨_,hv,rfl⟩).elim
        · constructor
          · intro k
            rw [Set.mem_preimage,off hx] at k
            exact Or.inr ⟨hx,k⟩
          · rintro (⟨⟨_,w⟩,⟨hw,k⟩,rfl⟩|k)
            · exact (hx ⟨_,hw,rfl⟩).elim
            · rw [Set.mem_preimage,off hx]
              exact k.2
      rw [e]
      exact (image (hA.inter (ev i hS)) Set.inter_subset_left).union (hB.compl.inter (last i hS))
    · by_cases hx : x ∈ B
      · obtain ⟨⟨_,v⟩,hv,rfl⟩ := hx
        rw [on hv]
        exact Or.inr (hv.1 i)
      · rw [off hx]
        induction i using Fin.lastCases with
        | last => exact Or.inl (Fin.lastCases_last ..)
        | cast j =>
          rw [Fin.lastCases_castSucc]
          exact (es j x).imp_right And.left
    · by_cases hx : x ∈ B
      · obtain ⟨⟨_,v⟩,hv,rfl⟩ := hx
        obtain ⟨i,rfl⟩ : y ∈ Set.range v := by
          rw [range hv]
          exact hy
        exact ⟨i,on hv i⟩
      · obtain ⟨j,rfl⟩ := ee x y ⟨hy,hx⟩
        exact ⟨j.castSucc,by rw [off hx,Fin.lastCases_castSucc]⟩

end Neighbors

/-! ### Borel involutions along the edges -/

section Involutions
variable {m : ℕ} (c : X → Fin m)

/-- The point `x` has the color `a`, its image `f x` has the other color `b`, and `g` leads back. -/
def Start (f g : X → X) (a b : Fin m) (x : X) : Prop := a ≠ b ∧ c x = a ∧ c (f x) = b ∧ g (f x) = x

/-- Exchange `x` and `f x` if `f` and `g` are inverse to each other there and the colors are `a` and
`b`. -/
def exchange (f g : X → X) (a b : Fin m) (x : X) : X :=
  if Start c f g a b x then f x else if Start c g f b a x then g x else x

variable {c} {f g : X → X} {a b : Fin m} {x : X}

theorem Start.target (h : Start c f g a b x) :
    Start c g f b a (f x) ∧ ¬ Start c f g a b (f x) :=
  ⟨⟨h.1.symm,h.2.2.1,by rw [h.2.2.2]; exact h.2.1,by rw [h.2.2.2]⟩,
    fun k => h.1 (k.2.1.symm.trans h.2.2.1)⟩

theorem exchange_involutive : Function.Involutive (exchange c f g a b) := by
  intro x
  by_cases h : Start c f g a b x
  · rw [show exchange c f g a b x = f x from if_pos h,exchange,if_neg h.target.2,if_pos h.target.1]
    exact h.2.2.2
  by_cases k : Start c g f b a x
  · rw [show exchange c f g a b x = g x by rw [exchange,if_neg h,if_pos k],exchange,
      if_pos k.target.1]
    exact k.2.2.2
  · rw [show exchange c f g a b x = x by rw [exchange,if_neg h,if_neg k],exchange,if_neg h,if_neg k]

variable [MeasurableSpace X] [StandardBorelSpace X]

theorem start_borel (hc : Measurable c) (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | Start c f g a b x} := by
  by_cases h : a = b
  · rw [show {x | Start c f g a b x} = ∅ from Set.eq_empty_of_forall_notMem fun x k => k.1 h]
    exact MeasurableSet.empty
  · have e : {x | Start c f g a b x} = {x | c x = a} ∩ ({x | c (f x) = b} ∩ {x | g (f x) = x}) := by
      ext x
      exact and_iff_right h
    rw [e]
    exact (measurableSet_eq_fun hc measurable_const).inter
      ((measurableSet_eq_fun (hc.comp hf) measurable_const).inter
        (measurableSet_eq_fun (hg.comp hf) measurable_id))

theorem exchange_borel (hc : Measurable c) (hf : Measurable f) (hg : Measurable g) :
    Measurable (exchange c f g a b) :=
  Measurable.ite (start_borel hc hf hg) hf (Measurable.ite (start_borel hc hg hf) hg measurable_id)

/-- **Lemma 10.** Let every point of a Borel graph have at most `d` neighbors. Then there are
finitely many Borel involutions that move points only along edges, and every edge is exchanged by
one of them. -/
theorem lemma10 {Γ : SimpleGraph X} (borel : MeasurableSet {t : X × X | Γ.Adj t.1 t.2}) {d : ℕ}
    (deg : ∀ x, (Γ.neighborSet x).encard ≤ d) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → Equiv.Perm X), (∀ i x, s i (s i x) = x) ∧
      (∀ i, Measurable (s i)) ∧ (∀ i x, s i x = x ∨ Γ.Adj x (s i x)) ∧
      ∀ x y, Γ.Adj x y → ∃ i, s i x = y := by
  obtain ⟨e,he,es,ee⟩ := neighbors d Γ.Adj borel deg
  have sym : LocalHirschHyperfinite.FiniteNeighborColoring.Symmetric e := fun i x ne =>
    ee _ _ ((es i x).resolve_left ne).symm
  obtain ⟨c,hc,proper⟩ :=
    LocalHirschHyperfinite.FiniteNeighborColoring.exists_borel_greedy_coloring e he sym
  refine ⟨Fin d × Fin d × Fin (d+1) × Fin (d+1),inferInstance,
    fun t => (exchange_involutive (c := c) (f := e t.1) (g := e t.2.1) (a := t.2.2.1)
      (b := t.2.2.2)).toPerm,fun t x => exchange_involutive x,
    fun t => exchange_borel hc (he _) (he _),fun t x => ?_,fun x y h => ?_⟩
  · change exchange c (e t.1) (e t.2.1) t.2.2.1 t.2.2.2 x = x ∨
      Γ.Adj x (exchange c (e t.1) (e t.2.1) t.2.2.1 t.2.2.2 x)
    unfold exchange
    split_ifs
    · exact es _ x
    · exact es _ x
    · exact Or.inl rfl
  · obtain ⟨i,rfl⟩ := ee x y h
    obtain ⟨j,hj⟩ := ee _ x h.symm
    exact ⟨(i,j,c x,c (e i x)),if_pos ⟨proper i x h.ne',rfl,rfl,hj⟩⟩

end Involutions

/-! ### The theorem for graphs -/

section Graphs
variable [MeasurableSpace X]

/-- **A uniformly Borel amenable graph**, after Elek and Timár. For every `ε > 0` there are a radius
`R` and a Borel function `p` with the following properties. For every vertex `x` the function `p x`
is a probability distribution on the vertices at distance at most `R` from `x`. The distributions of
two neighbors differ by at most `ε` in total. -/
def UniformlyAmenableGraph (Γ : SimpleGraph X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (R : ℕ) (p : X → X → ℝ),
    Measurable (fun t : X × X => p t.1 t.2) ∧ (∀ x z, 0 ≤ p x z) ∧
    (∀ x z, p x z ≠ 0 → Near Γ R x z) ∧ (∀ x, ∑ᶠ z, p x z = 1) ∧
    ∀ x y, Γ.Adj x y → ∑ᶠ z, |p x z-p y z| ≤ ε

omit [MeasurableSpace X] in
/-- Along a path the differences add up. -/
theorem diff_near {Γ : SimpleGraph X} {p : X → X → ℝ} (sum : ∀ x, ∑ᶠ z, p x z = 1) {δ : ℝ}
    (hδ : 0 ≤ δ) (step : ∀ x y, Γ.Adj x y → ∑ᶠ z, |p x z-p y z| ≤ δ) {n : ℕ} {x y : X}
    (h : Near Γ n x y) : ∑ᶠ z, |p x z-p y z| ≤ n*δ := by
  obtain ⟨w,hw⟩ := h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) hδ)
  clear hw
  induction w with
  | nil => simp
  | @cons x v y h w ih =>
    obtain ⟨U,-,-,one⟩ := common (finite_of_sum (sum x)) (finite_of_sum (sum v))
    obtain ⟨V,-,-,two⟩ := common (finite_of_sum (sum v)) (finite_of_sum (sum y))
    obtain ⟨W,-,-,three⟩ := common (finite_of_sum (sum x)) (finite_of_sum (sum y))
    have a := step x v h
    rw [sum_on (U := U ∪ V ∪ W) fun z hz => by simp [one z hz]] at a
    rw [sum_on (U := U ∪ V ∪ W) fun z hz => by simp [two z hz]] at ih
    rw [sum_on (U := U ∪ V ∪ W) fun z hz => by simp [three z hz]]
    calc
      _ ≤ ∑ z ∈ U ∪ V ∪ W, (|p x z-p v z|+|p v z-p y z|) :=
        Finset.sum_le_sum fun z _ => abs_sub_le _ _ _
      _ ≤ δ+w.length*δ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add a ih
      _ = _ := by rw [SimpleGraph.Walk.length_cons,Nat.cast_succ]; ring

/-- **Theorem 3.** Let `Γ` be a Borel graph of bounded degree on a standard Borel space. If `Γ` is
uniformly Borel amenable, then it is hyperfinite and toastable, and its asymptotic separation index
is at most one. If some component is infinite, then the index is equal to one. -/
theorem theorem3 [StandardBorelSpace X] {Γ : SimpleGraph X}
    (borel : MeasurableSet {t : X × X | Γ.Adj t.1 t.2})
    (degree : ∃ d : ℕ, ∀ x, (Γ.neighborSet x).encard ≤ d) (amenable : UniformlyAmenableGraph Γ) :
    HyperfiniteGraph Γ ∧ Toastable Γ ∧ asi Γ ≤ 1 ∧ (¬ ComponentFinite Γ → asi Γ = 1) := by
  obtain ⟨d,deg⟩ := degree
  obtain ⟨ι,_,s,inv,meas,stay,cover⟩ := lemma10 borel deg
  -- the free group acts by these involutions
  let _ : MulAction (FreeGroup ι) X := MulAction.compHom X (FreeGroup.lift s)
  have act (g : FreeGroup ι) (x : X) : g • x = FreeGroup.lift s g x := rfl
  have gen (i : ι) (x : X) : FreeGroup.of i • x = s i x := by rw [act,FreeGroup.lift_apply_of]
  have gen' (i : ι) (x : X) : (FreeGroup.of i)⁻¹ • x = s i x := by
    rw [inv_smul_eq_iff,gen,inv]
  have hm (g : FreeGroup ι) : Measurable fun x : X => g • x := by
    induction g using FreeGroup.induction_on with
    | one => simpa using measurable_id'
    | of i => simpa only [gen] using meas i
    | inv_of i _ => simpa only [gen'] using meas i
    | mul a b ha hb =>
      simp only [mul_smul]
      exact ha.comp hb
  have edge : EdgesIn Γ (Finset.univ.image (FreeGroup.of : ι → FreeGroup ι)) := fun x y h => by
    obtain ⟨i,hi⟩ := cover x y h
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),Or.inl ((gen i x).trans hi)⟩
  refine theorem2 hm (fun T ε hε => ?_) borel edge
  -- every element moves the points by a bounded distance
  have one (i : ι) (x : X) : Near Γ 1 x (s i x) := by
    rcases stay i x with e|h
    · rw [e]
      exact ⟨.nil,Nat.zero_le _⟩
    · exact ⟨h.toWalk,le_rfl⟩
  have len (g : FreeGroup ι) : ∃ n, ∀ x : X, Near Γ n x (g • x) := by
    induction g using FreeGroup.induction_on with
    | one => exact ⟨0,fun x => by rw [one_smul]; exact ⟨.nil,le_rfl⟩⟩
    | of i => exact ⟨1,fun x => by rw [gen]; exact one i x⟩
    | inv_of i _ => exact ⟨1,fun x => by rw [gen']; exact one i x⟩
    | mul a b ha hb =>
      obtain ⟨m,hm⟩ := ha
      obtain ⟨n,hn⟩ := hb
      refine ⟨n+m,fun x => ?_⟩
      obtain ⟨v,hv⟩ := hn x
      obtain ⟨w,hw⟩ := hm (b • x)
      rw [mul_smul]
      exact ⟨v.append w,by rw [SimpleGraph.Walk.length_append]; omega⟩
  choose n hn using len
  obtain ⟨R,p,mp,nonneg,supp,sum,step⟩ := amenable (ε/((T.sup n : ℕ)+1)) (by positivity)
  refine ⟨words (Finset.univ.image FreeGroup.of) R,p,mp,nonneg,
    fun x z h => (near_bounded hm borel edge R).near x z (supp x z h),sum,fun x g hg => ?_⟩
  refine (diff_near sum (by positivity) step (hn g x)).trans ?_
  have le : (n g : ℝ) ≤ (T.sup n : ℕ)+1 :=
    (Nat.cast_le.mpr (Finset.le_sup (f := n) hg)).trans (le_add_of_nonneg_right zero_le_one)
  rw [mul_div_assoc']
  exact div_le_of_le_mul₀ (by positivity) hε.le (by nlinarith)

end Graphs
end AmenableToasts
