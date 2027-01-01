import FiniteSeries.FC

/-! # Colorings that read a finite window

The series coloring lemma of the paper is stated for Borel colorings. Here the
same induction is run for rules that read finitely many translates of a finite
observation. The finite group `H` explaining collisions is chosen before the
action, the observation and the window in which the explanation is tested. -/

noncomputable section
namespace NilpotentQuotients
open FiniteSeries FiniteSeries.Paint Set
open scoped Classical Pointwise

variable {G : Type} [Group G]

section Rules
variable {X Y Z Z' : Type} [MulAction G X] {f : X → Y}

/-- `c` is computed from finitely many translates of the observation `f`. -/
def Reads (G : Type) [Group G] [MulAction G X] (f : X → Y) (c : X → Z) : Prop :=
  ∃ V : Finset G, ∀ x y : X, (∀ g ∈ V, f (g • x) = f (g • y)) → c x = c y

theorem Reads.rule {c : X → Z} (h : Reads G f c) (W : Finset G) {z : X → Z'}
    (r : ∀ x y, c x = c y → (∀ t ∈ W, c (t • x) = c (t • y)) → z x = z y) :
    Reads G f z := by
  obtain ⟨V,hV⟩ := h
  refine ⟨V ∪ V*W,fun x y e => r x y (hV x y fun g hg => e g (Finset.mem_union_left _ hg)) ?_⟩
  intro t ht
  apply hV
  intro g hg
  simpa only [mul_smul] using e (g*t) (Finset.mem_union_right _ (Finset.mul_mem_mul hg ht))

theorem Reads.pi {I : Type} [Finite I] {u : X → I → Z}
    (h : ∀ i, Reads G f (fun x => u x i)) : Reads G f u := by
  have := Fintype.ofFinite I
  choose V hV using h
  exact ⟨Finset.univ.biUnion V,fun x y e => funext fun i => hV i x y fun g hg =>
    e g (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩)⟩

theorem Reads.comp {c : X → Z} (h : Reads G f c) (u : Z → Z') : Reads G f (fun x => u (c x)) :=
  h.rule ∅ fun _ _ e _ => congrArg u e

end Rules

section Colors
variable {X Y : Type} [MulAction G X] {f : X → Y}

/-- A collision across `t` is explained by an element of `H` on the window `V`. -/
def Hit (f : X → Y) (V : Finset G) (H : Subgroup G) (t : G) (x : X) :=
  ∃ a ∈ H, ∀ b ∈ V, f (b • a • x) = f (b • t • x)

def Detect (f : X → Y) (V : Finset G) (K H : Subgroup G) (T : Finset G) (c : X → ℕ) :=
  Reads G f c ∧ (∀ a ∈ K, ∀ x, c (a • x) = c x) ∧
    ∀ t ∈ T, ∀ x, c (t • x) = c x → Hit f V H t x

variable {V W T : Finset G} {J D H K : Subgroup G} {c : X → ℕ}

/-- One color reduction, passing from `J`-invariance to `D`-invariance. -/
theorem reduce (old : Detect f V J H T c)
    (sub : D ≤ J) (d : Descent D J W) (inc : T ⊆ W)
    {v : ℕ} (pos : 0 < v) (bound : ∀ x, c x < 2^v) :
    ∃ z : X → ℕ, Detect f V D H T z ∧ ∀ x, z x < (2*v)^W.card := by
  let _ : MeasurableSpace X := ⊤
  let _ : DiscreteMeasurableSpace X := ⟨fun _ => trivial⟩
  obtain ⟨b,hb⟩ := bits v
  let Z := ↥W → Fin v × Bool
  let e := (Fintype.equivFin Z).symm
  have size : Fintype.card Z = (2*v)^W.card := by
    simp [Z,mul_comm]
  let fits (p : Z) (x : X) := ∀ i, b (c x) (p i).1 = (p i).2
  let ok (p : Z) (x : X) := fits p x ∧
    ∀ t : ↥W, fits p (t.val • x) → c (t.val • x) = c x
  have ex (x) : ∃ i, ok (e i) x := by
    have hit (t : ↥W) : ∃ i, b (c (t.val • x)) i = b (c x) i → c (t.val • x) = c x := by
      by_contra! no
      exact (no ⟨0,pos⟩).2 (hb _ _ (bound _) (bound _) (funext fun i => (no i).1))
    choose k hk using hit
    obtain ⟨i,h⟩ := e.surjective (fun t => (k t,b (c x) (k t)))
    exact ⟨i, by rw [h];exact ⟨fun _ => rfl,fun t ht => hk t (ht t)⟩⟩
  obtain ⟨a,_,ha,mn⟩ := first_piece (fun i => ok (e i)) (fun i => Measurable.of_discrete) ex
  have inv (g) (hg : g ∈ D) (x) : a (g • x) ≤ a x := by
    apply mn
    refine ⟨by unfold fits;rw [old.2.1 _ (sub hg)];exact (ha _).1,?_⟩
    intro t mt
    obtain ⟨u,hu,y,hy,eq⟩ := d _ t.property _ hg
    have q : c (t.val • g • x) = c (u • x) := by
      rw [← mul_smul,eq,mul_smul,old.2.1 _ hy]
    rw [q,old.2.1 _ (sub hg)]
    exact (ha x).2 ⟨u,hu⟩ (by unfold fits at mt;rw [q] at mt;exact mt)
  refine ⟨fun x => (a x).val,⟨?_,?_,?_⟩,fun x => size ▸ (a x).isLt⟩
  · apply old.1.rule W
    intro x y h k
    have same (p) : ok p x ↔ ok p y := by
      unfold ok fits
      simp_rw [h,show ∀ t : ↥W, c (t.val • x) = c (t.val • y) from fun t => k _ t.property]
    exact congrArg Fin.val (le_antisymm (mn _ _ ((same _).mpr (ha _)))
      (mn _ _ ((same _).mp (ha _))))
  · intro g hg x
    exact congrArg Fin.val (le_antisymm (inv g hg x)
      (by simpa using inv _ (D.inv_mem hg) (g • x)))
  · intro t ht x eq
    have v' := (ha (t • x)).1
    rw [show a (t • x) = a x from Fin.ext eq] at v'
    exact old.2.2 t ht x ((ha x).2 ⟨t,inc ht⟩ v')

/-- Two reductions per level of the binary tower. -/
theorem descend (W T : Finset G) (inc : T ⊆ W)
    (J : ℕ → Subgroup G) (sub : Monotone J) (step : ∀ i, Descent (J i) (J (i+1)) W)
    (H : Subgroup G) (n : ℕ) (c : X → ℕ) (old : Detect f V (J (2*n)) H T c)
    (bound : ∀ x, c x < tower (100*(W.card+1)^2) (n+2)) :
    ∃ z : X → ℕ, Detect f V (J 0) H T z ∧ ∀ x, z x < F (W.card+1) := by
  induction n generalizing c with
  | zero => exact ⟨c,old,bound⟩
  | succ n ih =>
    let b := W.card+1
    let v := tower (100*b^2) n
    let u := 2^v
    have p : 0 < b := Nat.succ_pos _
    have h : 100*b^2 ≤ v := le_trans (Nat.le_add_right _ _) (base_le _ n)
    have pu : 0 < u := pow_pos (by decide) _
    have a : ∀ x, c x < 2^(2^u) := bound
    rw [show 2*(n+1) = 2*n+1+1 by omega] at old
    obtain ⟨y,d,e⟩ := reduce old (sub (Nat.le_succ _)) (step _) inc (pow_pos (by decide) _) a
    have q (x) : y x < 2^(2*u*b) :=
      (e x).trans_le ((Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)).trans
        (second_step b u pu))
    obtain ⟨z,l,s⟩ := reduce d (sub (Nat.le_succ _)) (step _) inc (by positivity) q
    apply ih z l
    intro x
    exact (s x).trans_le ((Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)).trans
      (first_step p h))

/-- The least pattern seen from the orbit of a finite group. -/
theorem rank [Finite Y] (K : Subgroup G) (fin : (↑K : Set G).Finite) (V : Finset G) (f : X → Y) :
    ∃ (N : ℕ) (r : X → ℕ), Reads G f r ∧ (∀ x, r x < N) ∧
      (∀ a ∈ K, ∀ x, r (a • x) = r x) ∧ ∀ x y, r x = r y →
        ∃ a ∈ K, ∀ b ∈ V, f (b • a • x) = f (b • y) := by
  let A := fin.toFinset
  have ma (g) : g ∈ A ↔ g ∈ K := fin.mem_toFinset
  let U := V*A
  have := Fintype.ofFinite Y
  let e := Fintype.equivFin (↥U → Y)
  let pat (x : X) : ℕ := (e fun b => f (b.val • x)).val
  have ne : (A : Finset G).Nonempty := ⟨1,(ma _).mpr K.one_mem⟩
  let r (x : X) := A.inf' ne (fun k => pat (k • x))
  have at' (x) : ∃ k ∈ K, r x = pat (k • x) := by
    obtain ⟨k,hk,h⟩ := Finset.exists_mem_eq_inf' ne (fun k => pat (k • x))
    exact ⟨k,(ma _).mp hk,h⟩
  have lo (x k) (hk : k ∈ K) : r x ≤ pat (k • x) := Finset.inf'_le _ ((ma _).mpr hk)
  refine ⟨Fintype.card (↥U → Y),r,?_,fun x => ?_,?_,?_⟩
  · refine ⟨U*A,fun x y h => ?_⟩
    apply Finset.inf'_congr ne rfl
    intro k hk
    apply congrArg (fun z => (e z).val)
    funext b
    simpa only [mul_smul] using h (b.val*k) (Finset.mul_mem_mul b.property hk)
  · obtain ⟨k,_,h⟩ := at' x
    rw [h]
    exact (e _).isLt
  · have le (a) (ha : a ∈ K) (x) : r x ≤ r (a • x) := by
      obtain ⟨k,hk,h⟩ := at' (a • x)
      rw [h,← mul_smul]
      exact lo _ _ (K.mul_mem hk ha)
    intro a ha x
    exact le_antisymm (by simpa using le _ (K.inv_mem ha) (a • x)) (le a ha x)
  · intro x y h
    obtain ⟨k,hk,hx⟩ := at' x
    obtain ⟨l,hl,hy⟩ := at' y
    have q := e.injective (Fin.ext (hx.symm.trans (h.trans hy)))
    refine ⟨l⁻¹*k,K.mul_mem (K.inv_mem hl) hk,?_⟩
    intro b hb
    have m : b*l⁻¹ ∈ U := Finset.mul_mem_mul hb ((ma _).mpr (K.inv_mem hl))
    have z := congrFun q ⟨_,m⟩
    simpa only [← mul_smul,mul_assoc,inv_mul_cancel,mul_one] using
      (show f ((b*l⁻¹) • k • x) = f ((b*l⁻¹) • l • y) from z)

/-- Greedy coloring by the finite list `W`, processing the ranks in order. -/
theorem initial [Finite Y] (K : Subgroup G) (fin : (↑K : Set G).Finite) (W : Finset G)
    (cl : Closed K W) (T : Finset G) (sub : T ⊆ W) (sym : ∀ t ∈ T, t⁻¹ ∈ T)
    (f : X → Y) (V : Finset G) :
    ∃ c : X → ℕ, Detect f V K K T c ∧ ∀ x, c x ≤ W.card := by
  obtain ⟨N,r,m,lt,i,h⟩ := rank K fin V f
  have stage (n) : Reads G f (fun x => (r x,paint W r n x)) := by
    induction n with
    | zero => exact m.comp fun a => (a,0)
    | succ n ih =>
      apply ih.rule W
      intro x y e k
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      have s : (fun t : ↥W => paint W r n (t.val • x)) = fun t => paint W r n (t.val • y) :=
        funext fun t => (Prod.mk.inj (k _ t.property)).2
      simp only [paint,insertAt,e₁,e₂,s]
  let c x := paint W r (r x+1) x
  have mc : Reads G f c := by
    have a := m.comp (fun n : ℕ => n)
    have b : Reads G f (fun x => fun n : Fin N => (r x,paint W r (n.val+1) x)) :=
      Reads.pi fun n => stage _
    apply b.rule ∅
    intro x y e _
    have u := congrFun e ⟨r x,lt x⟩
    obtain ⟨u₁,u₂⟩ := Prod.mk.inj u
    unfold c
    rw [← u₁]
    exact u₂
  have p (x) : c x ≤ W.card ∧ ∀ t : ↥W, paint W r (r x) (t.val • x) ≠ c x := by
    unfold c
    rw [paint,insertAt,ite_eq_left rfl]
    exact Nat.find_spec (missing _)
  have diff (x) (t) (ht : t ∈ T) (l : r (t • x) < r x) : c (t • x) ≠ c x := by
    have v := (p x).2 ⟨t,sub ht⟩
    rw [stable W r _ _ l] at v
    exact v
  refine ⟨c,⟨mc,?_,?_⟩,fun x => (p x).1⟩
  · intro a ha x
    unfold c
    rw [i _ ha,paint_inv cl i _ _ ha]
  · intro t ht x eq
    have e : r (t • x) = r x := by
      refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt fun v => diff x t ht v eq)
      intro l
      exact diff (t • x) _ (sym t ht) (by simpa using l) (by simpa using eq.symm)
    exact h _ _ e.symm

end Colors

section Induction
variable {Q : Type} [Group Q] {π : G →* Q} {R N M : Subgroup G} {T : Finset G}

/-- The lemma at a term `N`. The group `H` precedes all the finite data of an action. -/
def AtTerm (π : G →* Q) (R N : Subgroup G) (T : Finset G) : Prop :=
  ∀ K : Subgroup G, (↑K : Set G).Finite → K ≤ R → K ≤ π.ker →
  ∀ W : Finset G, (∀ w ∈ W, w ∈ R) → Width K N T W →
    ∃ H : Subgroup G, (↑H : Set G).Finite ∧ H ≤ R ∧ H ≤ π.ker ∧
      ∀ (X : Type) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y) (V : Finset G),
        ∃ c : X → ℕ, Detect f V K H T c ∧ ∀ x, c x < F (W.card+1)

theorem start (sym : ∀ t ∈ T, t⁻¹ ∈ T) : AtTerm π R ⊥ T := by
  intro K fin r s W _ w
  have cl : Closed K W := by
    intro t ht a ha
    obtain ⟨u,hu,b,hb,e⟩ := w.2 t ht a ha
    rw [Subgroup.mem_bot, mul_inv_eq_one] at e
    exact ⟨u,hu,b,hb,(mul_inv_eq_iff_eq_mul.mp e)⟩
  refine ⟨K,fin,r,s,?_⟩
  intro X _ Y _ f V
  obtain ⟨c,h,l⟩ := initial K fin W cl T w.1 sym f V
  refine ⟨c,h,fun x => ?_⟩
  apply (l x).trans_lt
  unfold F
  exact lt_trans (show W.card < 100*(W.card+1)^2 by nlinarith)
    (lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self)

theorem successor [N.Normal] (loc : LocallyFinite π)
    (le : M ≤ π.ker) (slow : Slow N M) (old : AtTerm π R N T) : AtTerm π R M T := by
  intro K fin r s W v w
  obtain ⟨U,um,ur,err⟩ := errors_of_width fin w r v
  let A := fin.toFinset
  have ka (g) : g ∈ A ↔ g ∈ K := fin.mem_toFinset
  let S := Alphabet.symmetrize (W ∪ A)
  have sk (g) (h : g ∈ K) : g ∈ S.T := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_right _ ((ka _).mpr h)))
  have sw : W ⊆ S.T := fun _ h => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have sr (g) (h : g ∈ S.T) : g ∈ R := by
    have sub : ∀ a ∈ W ∪ A, a ∈ R := fun a l => (Finset.mem_union.mp l).elim (v a)
      (fun h => r ((ka _).mp h))
    rcases Finset.mem_insert.mp h with rfl|l
    · exact R.one_mem
    rcases Finset.mem_union.mp l with a|b
    · exact sub g a
    obtain ⟨a,ha,rfl⟩ := Finset.mem_inv.mp b
    exact R.inv_mem (sub a ha)
  obtain ⟨n,hn,Y',rep,y⟩ := slow U um S 10 (100+T.card+A.card)
  let i := 2*(n+2)
  let L := J K U S i
  have li : L ≤ π.ker := j_sub s (fun g h => le (um g h)) S i
  have lr : L ≤ R := (Subgroup.closure_le _).mpr (union_subset r
    ((Subgroup.closure_le _).mp (err_sub ur sr (2*i))))
  have lf : (↑L : Set G).Finite := loc _ (fin.union (err_finite U S (2*i)))
    ((Subgroup.closure_le _).mp li)
  let B := T*insert 1 Y'*A
  have wid : Width L N T B := wide sk ka (by unfold i;omega) rep T
  have br : ∀ a ∈ B, a ∈ R := by
    intro a h
    obtain ⟨x,hx,b,hb,rfl⟩ := Finset.mem_mul.mp h
    obtain ⟨t,ht,y,hy,rfl⟩ := Finset.mem_mul.mp hx
    apply R.mul_mem _ (r ((ka _).mp hb))
    apply R.mul_mem (v _ (w.1 ht))
    rcases Finset.mem_insert.mp hy with rfl|e
    · exact R.one_mem
    exact err_sub ur sr _ (rep.1 _ e)
  obtain ⟨H,hf,hr,hk,color⟩ := old L lf lr li B br wid
  refine ⟨H,hf,hr,hk,?_⟩
  intro X _ Y _ f V
  obtain ⟨c,d,b⟩ := color X Y f V
  have a : B.card+1 ≤ T.card*(Y'.card+1)*A.card+1 := by
    apply Nat.succ_le_succ
    apply Finset.card_mul_le.trans
    exact Nat.mul_le_mul_right _ (Finset.card_mul_le.trans
      (Nat.mul_le_mul_left _ (Finset.card_insert_le _ _)))
  have bound (x) := (b x).trans_le (absorb_tower (n := n) (b := W.card+1)
    (by omega) (by omega) y (by omega) (Nat.succ_pos _) a)
  obtain ⟨z,ok,small⟩ := descend W T w.1 (J K U S) (j_mono ..)
    (chain_step sk sw err) H (n+2) c d bound
  exact ⟨z,⟨ok.1,fun g h => ok.2.1 g (k_sub K U S 0 h),ok.2.2⟩,small⟩

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [OrderTop ι] [WellFoundedLT ι]
  {L : ι → Subgroup G}

/-- Transfinite induction along the normal series. -/
theorem along (loc : LocallyFinite π) (s : Series π L)
    (slow : ∀ i j, i ⋖ j → Slow (L i) (L j)) (R : Subgroup G)
    (T : Finset G) (sym : ∀ t ∈ T, t⁻¹ ∈ T) (i : ι) : AtTerm π R (L i) T := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases e : i = ⊥
    · rw [e,s.start]
      exact start sym
    by_cases j : ∃ j, j ⋖ i
    · obtain ⟨j,hj⟩ := j
      have := s.norm j
      exact successor loc (s.le _) (slow j i hj) (ih j hj.1)
    intro K fin k l W v w
    obtain ⟨U,h,_,err⟩ := errors_of_width fin w k v
    obtain ⟨a,ha,u⟩ := s.earlier i (bot_lt_iff_ne_bot.mpr e) j U h
    apply ih a ha K fin k l W v
    refine ⟨w.1,?_⟩
    intro t ht b hb
    obtain ⟨r,hr,q,hq,h⟩ := err t ht b hb
    exact ⟨r,hr,q,hq,u _ h⟩

/-- **Finite-window coloring lemma.** For a locally finite kernel with a slow
normal series, `F (|T|+1)` colors suffice for every finite invariance group. -/
theorem uniform (loc : LocallyFinite π) (s : Series π L)
    (slow : ∀ i j, i ⋖ j → Slow (L i) (L j)) (T : Finset G) (sym : ∀ t ∈ T, t⁻¹ ∈ T)
    (K : Subgroup G) (fin : (↑K : Set G).Finite) (h : K ≤ π.ker) :
    ∃ H : Subgroup G, (↑H : Set G).Finite ∧ H ≤ π.ker ∧
      ∀ (X : Type) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y) (V : Finset G),
        ∃ c : X → ℕ, Reads G f c ∧ (∀ x, c x < F (T.card+1)) ∧
          (∀ a ∈ K, ∀ x, c (a • x) = c x) ∧
          ∀ t ∈ T, ∀ x, c (t • x) = c x → ∃ a ∈ H, ∀ b ∈ V, f (b • a • x) = f (b • t • x) := by
  have a := along loc s slow ⊤ T sym ⊤
  rw [s.finish] at a
  have w : Width K π.ker T T := by
    refine ⟨Finset.Subset.refl _,fun t ht b hb => ⟨_,ht,1,K.one_mem,?_⟩⟩
    simpa only [inv_one,mul_one] using Subgroup.Normal.conj_mem _ (h hb) t
  obtain ⟨H,hf,_,hk,color⟩ := a K fin le_top h T (fun _ _ => Subgroup.mem_top _) w
  refine ⟨H,hf,hk,fun X _ Y _ f V => ?_⟩
  obtain ⟨c,d,b⟩ := color X Y f V
  exact ⟨c,d.1,b,d.2.1,d.2.2⟩

/-- The form used when the tested moves are `m*t*m'` with `m,m'` in a prescribed
finite set of kernel elements. The number of colors depends only on `|T|`. -/
theorem palette (loc : LocallyFinite π) (s : Series π L)
    (slow : ∀ i j, i ⋖ j → Slow (L i) (L j)) (T : Finset G) (sym : ∀ t ∈ T, t⁻¹ ∈ T)
    (M : Finset G) (hM : ∀ a ∈ M, a ∈ π.ker) :
    ∃ E : Finset G, (∀ e ∈ E, e ∈ π.ker) ∧
      ∀ (X : Type) [MulAction G X] (Y : Type) [Finite Y] (f : X → Y) (V : Finset G),
        ∃ q : X → Fin (F (T.card+1)), Reads G f q ∧
          ∀ x : X, ∀ g ∈ M*T*M, q x = q (g • x) →
            ∃ e ∈ E, ∀ a ∈ V, f (a • g • x) = f (a • e • x) := by
  let K := Subgroup.closure (↑M : Set G)
  have kf : (↑K : Set G).Finite := loc _ M.finite_toSet hM
  have kk : K ≤ π.ker := (Subgroup.closure_le _).mpr hM
  have mk (a) (h : a ∈ M) : a ∈ K := Subgroup.subset_closure h
  obtain ⟨H,hf,hk,color⟩ := uniform loc s slow T sym K kf kk
  let E := M*hf.toFinset*M
  refine ⟨E,?_,?_⟩
  · intro e he
    obtain ⟨x,hx,b,hb,rfl⟩ := Finset.mem_mul.mp he
    obtain ⟨a,ha,h,hh,rfl⟩ := Finset.mem_mul.mp hx
    exact π.ker.mul_mem (π.ker.mul_mem (hM _ ha) (hk (hf.mem_toFinset.mp hh))) (hM _ hb)
  intro X _ Y _ f V
  obtain ⟨c,hc,b,inv,hit⟩ := color X Y f (V*M)
  refine ⟨fun x => ⟨c x,b x⟩,hc.rule ∅ fun x y e _ => Fin.ext e,?_⟩
  intro x g hg e
  obtain ⟨y,hy,m',hm',rfl⟩ := Finset.mem_mul.mp hg
  obtain ⟨m,hm,t,ht,rfl⟩ := Finset.mem_mul.mp hy
  have e' : c (t • m' • x) = c (m' • x) := by
    have q : c x = c ((m*t*m') • x) := congrArg Fin.val e
    rw [mul_smul,mul_smul,inv _ (mk _ hm)] at q
    rw [← q,inv _ (mk _ hm')]
  obtain ⟨a,ha,z⟩ := hit t ht _ e'
  refine ⟨m*a*m',Finset.mul_mem_mul (Finset.mul_mem_mul hm (hf.mem_toFinset.mpr ha)) hm',?_⟩
  intro v hv
  have l := z (v*m) (Finset.mul_mem_mul hv hm)
  simpa only [mul_smul] using l.symm

end Induction
end NilpotentQuotients
