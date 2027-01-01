import PolycyclicQuotients.Single
import SolvableProof.Boards

/-! # Charts for all subgroups

Theorem 12. Let all subgroups of `G` be finitely generated. If one number `k` of indices suffices
for charts that serve a single subgroup, then it suffices for charts that serve all subgroups. A
chart for `K` also works near `K` (Lemma 15), rules for different sets of subgroups can be merged
without new indices (Lemma 16), and an induction from large to small subgroups ends at `K = 1`. -/

noncomputable section
namespace PolycyclicQuotients
open MetabelianHyperfinite
open LocalHirschHyperfinite.FiniteNeighborColoring
open SolvableHyperfinite (Reads reads_greedy greedy_preserves)
open SolvableHyperfinite.Charts (Name Valid)
open scoped Classical Pointwise

variable {G : Type} [Group G]

/-- A finite symmetric set that contains `1` and `V`. -/
def sym (V : Finset G) : Finset G := insert 1 (V ∪ V⁻¹)

theorem sym_mem {V : Finset G} {g : G} (h : g ∈ V) : g ∈ sym V :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ h)

theorem sym_one (V : Finset G) : 1 ∈ sym V := Finset.mem_insert_self _ _

theorem sym_inv (V : Finset G) (s : G) (hs : s ∈ sym V) : s⁻¹ ∈ sym V := by
  rcases Finset.mem_insert.mp hs with rfl|h
  · rw [inv_one]
    exact sym_one V
  apply Finset.mem_insert_of_mem
  rcases Finset.mem_union.mp h with h|h
  · exact Finset.mem_union_right _ (Finset.inv_mem_inv h)
  · exact Finset.mem_union_left _ (Finset.mem_inv'.mp h)

/-! ### Names of points -/

section Points
variable {X : Type} [MulAction G X] {q : ℕ}

/-- The coloring `f` detects `T`. -/
def Detects {Y C : Type} [MulAction G Y] (f : Y → C) (T : Finset G) : Prop :=
  ∀ t ∈ T, ∀ y, t • y ≠ y → f (t • y) ≠ f y

theorem Detects.mono {f : X → Fin q} {T T' : Finset G} (h : Detects f T) (s : T' ⊆ T) :
    Detects f T' := fun t ht y => h t (s ht) y

theorem Detects.eq {f : X → Fin q} {T : Finset G} (h : Detects f T) {t : G} (ht : t ∈ T) {x : X}
    (e : f (t • x) = f x) : t • x = x := not_imp_not.mp (h t ht x) e

/-- The name of a point. -/
def name (f : X → Fin q) (x : X) : Name G q := ⟨fun g => f (g • x)⟩

@[simp] theorem name_at (f : X → Fin q) (x : X) (g : G) : name f x g = f (g • x) := rfl

theorem name_smul (f : X → Fin q) (g : G) (x : X) :
    g • (name f x : Name G q) = name f (g • x) :=
  Name.ext fun v => by simp [mul_smul]

/-- The name of `x` is valid for the stabilizer of `x`. -/
theorem valid_name {f : X → Fin q} {T : Finset G} (h : Detects f T) (x : X) :
    Valid (MulAction.stabilizer G x) (MulAction.stabilizer G x) T (name f x) where
  coset v w m := by
    have e : (v⁻¹*w) • x = x := m
    rw [name_at,name_at]
    conv_lhs => rw [← e,smul_smul,mul_inv_cancel_left]
  detect s hs v e := by
    have e : f (s • v • x) = f (v • x) := by simpa [mul_smul] using e.symm
    have := h.eq hs e
    change (v⁻¹*(s*v)) • x = x
    rw [mul_smul,mul_smul,this,inv_smul_smul]

/-- Conversely, a name that is valid for `K` is the name of the point `K` of `G/K`. -/
theorem valid_point {K : Subgroup G} {T : Finset G} {z : Name G q} (hz : Valid K K T z) :
    ∃ f : G ⧸ K → Fin q, Detects f T ∧ name f ((1 : G) : G ⧸ K) = z := by
  let f : G ⧸ K → Fin q :=
    Quotient.lift z fun v w m => hz.coset (QuotientGroup.leftRel_apply.mp m)
  refine ⟨f,?_,Name.ext fun v => ?_⟩
  · intro t ht x ne e
    induction x using QuotientGroup.induction_on with
    | H v =>
      refine ne ?_
      have := hz.detect ht v (show z v = z (t*v) from e.symm)
      exact (QuotientGroup.eq.mpr this).symm
  · change z (v*1) = z v
    rw [mul_one]

end Points

/-! ### Rules -/

/-- A rule with `k` indices, the moves `P`, the representatives `R` and the tests `T`. It consists
of sets `D j` of names and maps `r j` that depend only on the values of a name on a finite set. For
every action and every coloring `f` that detects `T`, the centers `r j (name f x) • x` of two points
`x` and `g • x` agree if `g ∈ P` and if the names of both points lie in `D j`. The rule covers the
points whose stabilizer belongs to `N`. -/
structure Rule (k : ℕ) (P R T : Finset G) (N : Set (Subgroup G)) : Prop where
  one : 1 ∈ T
  symm : ∀ t ∈ T, t⁻¹ ∈ T
  rule : ∀ q, T.card < q → ∃ (D : Fin k → Set (Name G q)) (r : Fin k → Name G q → G)
    (W : Finset G), (∀ j, ∀ z ∈ D j, r j z ∈ R) ∧
    (∀ y z : Name G q, (∀ w ∈ W, y w = z w) →
      ∀ j, (y ∈ D j ↔ z ∈ D j) ∧ (y ∈ D j → r j y = r j z)) ∧
    ∀ (X : Type) [MulAction G X] (f : X → Fin q), Detects f T →
      (∀ x, MulAction.stabilizer G x ∈ N → ∃ j, name f x ∈ D j) ∧
      ∀ j, ∀ g ∈ P, ∀ x, name f x ∈ D j → name f (g • x) ∈ D j →
        r j (name f x) • x = r j (name f (g • x)) • g • x

theorem Rule.sub {k : ℕ} {P R T : Finset G} {N N' : Set (Subgroup G)} (h : Rule k P R T N)
    (s : N' ⊆ N) : Rule k P R T N' where
  one := h.one
  symm := h.symm
  rule q hq := by
    obtain ⟨D,r,W,mem,win,act⟩ := h.rule q hq
    exact ⟨D,r,W,mem,win,fun X _ f hf => ⟨fun x hx => (act X f hf).1 x (s hx),(act X f hf).2⟩⟩

/-! ### Fewer colors -/

/-- A greedy coloring of the names with `|T| + 1` colors. Names `s • y` and `y` with different
colors `y s` and `y 1` get different new colors for `s ∈ T`. -/
theorem recolor (T : Finset G) (symm : ∀ t ∈ T, t⁻¹ ∈ T) (q : ℕ) :
    ∃ c : Name G q → Fin (T.card+1), Reads G Name.see c ∧
      ∀ s ∈ T, ∀ y, y s ≠ y 1 → c (s • y) ≠ c y := by
  let edge (i : Fin T.card) (y : Name G q) : Name G q := (layerEnum T i).val • y
  have sy : Symmetric edge := by
    intro i y _
    refine ⟨(layerEnum T).symm ⟨(layerEnum T i).val⁻¹,symm _ (layerEnum T i).property⟩,?_⟩
    simp only [edge,Equiv.apply_symm_apply,inv_smul_smul]
  refine ⟨greedyColor edge fun y => (Name.see y).val,
    reads_greedy (m := q) (fun i => (layerEnum T i).val)
      ((SolvableHyperfinite.reads_id G Name.see).comp Fin.val) fun y => (Name.see y).isLt,
    fun s hs y ne => ?_⟩
  have e : edge ((layerEnum T).symm ⟨s,hs⟩) y = s • y := by simp [edge]
  have := greedy_preserves edge sy (fun y => (Name.see y).val) ((layerEnum T).symm ⟨s,hs⟩) y
  rw [e,Name.shift] at this
  exact (this fun k => ne (Fin.ext k).symm).symm

/-! ### Near one subgroup -/

/-- **Lemma 15.** A chart that serves `K` gives a rule that covers all subgroups `K'` which agree
with `K` on some finite set `F`. -/
theorem near [Countable G] {k : ℕ} {P R T : Finset G} {K : Subgroup G}
    (h : IsChart (⊤ : Subgroup G) (fun _ : Unit => k) (fun _ => P) (fun _ => R) {(K,K)} T) :
    ∃ F T' : Finset G, Rule k P R T' {K' | ∀ g ∈ F, g ∈ K' ↔ g ∈ K} := by
  -- the tests may contain the products in `coset_of_eq`
  obtain ⟨T,h,ratio⟩ : ∃ T, IsChart (⊤ : Subgroup G) (fun _ : Unit => k) (fun _ => P) (fun _ => R)
      {(K,K)} T ∧ R*P*R⁻¹ ⊆ T :=
    ⟨sym (T ∪ R*P*R⁻¹),h.more (fun _ h => sym_mem (Finset.mem_union_left _ h))
      (fun _ _ => Subgroup.mem_top _) (sym_inv _),fun _ h => sym_mem (Finset.mem_union_right _ h)⟩
  obtain ⟨D,r,mem,⟨cov,W,-,win⟩,ok⟩ := h.rule (T.card+1) (Nat.lt_succ_self _)
  let U := W ∪ R
  let U' := U ∪ U*P
  let C := U' ∪ T*U'
  let F := C⁻¹*C
  let T' := sym (T ∪ F)
  have hT : T ⊆ T' := fun _ h => sym_mem (Finset.mem_union_left _ h)
  have hF : F ⊆ T' := fun _ h => sym_mem (Finset.mem_union_right _ h)
  refine ⟨F,T',sym_one _,sym_inv _,fun q _ => ?_⟩
  obtain ⟨c,⟨V,hV⟩,hc⟩ := recolor T h.symm q
  let hat (z : Name G q) : Name G (T.card+1) := ⟨fun v => c (v • z)⟩
  have hat_smul (g : G) (z : Name G q) : hat (g • z) = g • hat z :=
    Name.ext fun v => by
      change c (v • g • z) = c ((v*g) • z)
      rw [mul_smul]
  refine ⟨fun j => {z | hat z ∈ D () j ∧ ∀ g ∈ F, z g = z 1 ↔ g ∈ K},fun j z => r () j (hat z),
    V*W ∪ insert 1 F,fun j z hz => mem () j _ hz.1,fun y z e j => ?_,fun X _ f hf => ?_⟩
  · have e' : ∀ w ∈ W, hat y w = hat z w := fun w hw => hV _ _ fun g hg => by
      rw [Name.shift,Name.shift,Name.move,Name.move]
      exact e _ (Finset.mem_union_left _ (Finset.mul_mem_mul hg hw))
    obtain ⟨a,b⟩ := win _ _ e' () j
    have o : y 1 = z 1 := e 1 (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have t : ∀ g ∈ F, y g = z g := fun g hg =>
      e g (Finset.mem_union_right _ (Finset.mem_insert_of_mem hg))
    refine ⟨and_congr a (forall₂_congr fun g hg => by rw [o,t g hg]),fun hy => b hy.1⟩
  -- which elements of `F` fix a point can be read off from its name
  have see (x : X) (g : G) (hg : g ∈ F) :
      (name f x : Name G q) g = (name f x : Name G q) 1 ↔ g ∈ MulAction.stabilizer G x := by
    rw [name_at,name_at,one_smul]
    exact ⟨fun e => hf.eq (hF hg) e,fun e => congrArg f e⟩
  refine ⟨fun x hx => ?_,fun j g hg x ⟨a,u⟩ ⟨b,_⟩ => ?_⟩
  · obtain ⟨⟨⟩,j,hj⟩ := cov (hat (name f x))
    exact ⟨j,hj,fun g hg => (see x g hg).trans (hx g hg)⟩
  have same (a : G) (ha : a ∈ F) : a ∈ MulAction.stabilizer G x ↔ a ∈ K :=
    (see x a ha).symm.trans (u a ha)
  let y := hat (name f x)
  have inC {v w : G} (hv : v ∈ C) (hw : w ∈ C) : v⁻¹*w ∈ F :=
    Finset.mul_mem_mul (Finset.inv_mem_inv hv) hw
  have sub : U' ⊆ C := Finset.subset_union_left
  obtain ⟨y',val,hy⟩ := SolvableHyperfinite.Charts.extend_one (le_refl K) h.symm le_rfl U' C sub
    Finset.subset_union_right y (fun v hv w hw m => by
      have m' := (same _ (inC hv hw)).mpr m
      have e : w • x = v • x := by
        have e : (v⁻¹*w) • x = x := m'
        conv_rhs => rw [← e,smul_smul,mul_inv_cancel_left]
      change c (v • name f x) = c (w • name f x)
      rw [name_smul,name_smul,e]) (fun s hs v hv e => by
      refine (same _ (inC (sub hv) (Finset.mem_union_right _ (Finset.mul_mem_mul hs hv)))).mp ?_
      have e : c (s • v • name f x) = c (v • name f x) := by
        rw [smul_smul]
        exact e.symm
      have e : (v • (name f x : Name G q)) s = (v • (name f x : Name G q)) 1 :=
        not_imp_not.mp (hc s hs _) e
      rw [name_smul,name_at,name_at,one_smul] at e
      have := hf.eq (hT hs) e
      change (v⁻¹*(s*v)) • x = x
      rw [mul_smul,mul_smul,this,inv_smul_smul])
  have inU {w : G} (hw : w ∈ W) : w ∈ U := Finset.mem_union_left _ hw
  have near1 : ∀ w ∈ W, y' w = y w := fun w hw => hy w (Finset.mem_union_left _ (inU hw))
  have near2 : ∀ w ∈ W, (g • y') w = (g • y) w := fun w hw => by
    rw [Name.move,Name.move]
    exact hy _ (Finset.mem_union_right _ (Finset.mul_mem_mul (inU hw) hg))
  have b : g • y ∈ D () j := by
    change hat (name f (g • x)) ∈ D () j at b
    rwa [← name_smul,hat_smul] at b
  obtain ⟨a1,a2⟩ := win _ _ near1 () j
  obtain ⟨b1,b2⟩ := win _ _ near2 () j
  have m := ok K K rfl y' val () g hg j (a1.mpr a) (b1.mpr b)
  rw [a2 (a1.mpr a),b2 (b1.mpr b)] at m
  have hv := mem () j _ a
  have hw := mem () j _ b
  have inR {w : G} (hw : w ∈ R) : w ∈ U := Finset.mem_union_right _ hw
  have m := coset_of_eq val (ratio (Finset.mul_mem_mul (Finset.mul_mem_mul hw hg)
    (Finset.inv_mem_inv hv))) m
  have m := (same _ (inC (sub (Finset.mem_union_left _ (inR hv)))
    (sub (Finset.mem_union_right _ (Finset.mul_mem_mul (inR hw) hg))))).mpr m
  have m : ((r () j y)⁻¹*(r () j (g • y)*g)) • x = x := m
  change r () j y • x = r () j (hat (name f (g • x))) • g • x
  rw [← name_smul,hat_smul]
  conv_lhs => rw [← m,smul_smul,mul_inv_cancel_left,mul_smul]

/-! ### Merging two rules -/

/-- Some element with the property `p`, if there is one. -/
def firstOf {α : Type} (p : α → Prop) : Option α := if h : ∃ a, p a then some h.choose else none

theorem firstOf_some {α : Type} {p : α → Prop} {a : α} (h : firstOf p = some a) : p a := by
  unfold firstOf at h
  split at h
  · rename_i e
    exact Option.some.inj h ▸ e.choose_spec
  · exact (Option.some_ne_none a h.symm).elim

theorem firstOf_none {α : Type} {p : α → Prop} (h : firstOf p = none) (a : α) : ¬ p a := by
  unfold firstOf at h
  split at h
  · exact (Option.some_ne_none _ h).elim
  · rename_i e
    exact fun k => e ⟨a,k⟩

theorem and_iff {a b c d : Prop} (h : a ↔ c) (k : a → (b ↔ d)) : a ∧ b ↔ c ∧ d :=
  ⟨fun ⟨x,y⟩ => ⟨h.mp x,(k x).mp y⟩,fun ⟨x,y⟩ => ⟨h.mpr x,(k (h.mpr x)).mpr y⟩⟩

/-- **Lemma 16.** Let the first rule have the moves `P` and the representatives `R₁`. If the second
rule has the moves `P ∪ P * R₁⁻¹ * R₁ * P`, then both can be merged into one rule with the moves `P`
and the same number of indices. -/
theorem merge {k : ℕ} {P R₁ T₁ R₂ T₂ : Finset G} {N₁ N₂ : Set (Subgroup G)}
    (symm : ∀ g ∈ P, g⁻¹ ∈ P) (h₁ : Rule k P R₁ T₁ N₁)
    (h₂ : Rule k (P ∪ P*R₁⁻¹*R₁*P) R₂ T₂ N₂) : ∃ R T : Finset G, Rule k P R T (N₁ ∪ N₂) := by
  let S := R₁⁻¹*R₁
  let T := sym (T₁ ∪ T₂ ∪ R₁*S*R₁⁻¹)
  have sub1 : T₁ ⊆ T := fun _ h => sym_mem
    (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have sub2 : T₂ ⊆ T := fun _ h => sym_mem
    (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  refine ⟨R₂ ∪ R₂*(P*S) ∪ R₁,T,sym_one _,sym_inv _,fun q hq => ?_⟩
  obtain ⟨D₁,r₁,W₁,mem₁,win₁,act₁⟩ := h₁.rule q ((Finset.card_le_card sub1).trans_lt hq)
  obtain ⟨D₂,r₂,W₂,mem₂,win₂,act₂⟩ := h₂.rule q ((Finset.card_le_card sub2).trans_lt hq)
  -- the pairs `(p,s)` that lead from a name to a name in `D₂ j`, past a name with the same center
  let good (j : Fin k) (z : Name G q) (a : G × G) : Prop := z ∈ D₁ j ∧ a.1 ∈ P ∧ a.2 ∈ S ∧
    a.2 • z ∈ D₁ j ∧ (a.1*a.2) • z ∈ D₂ j ∧ z (r₁ j (a.2 • z)*a.2) = z (r₁ j z)
  let r (j : Fin k) (z : Name G q) : G := if z ∈ D₂ j then r₂ j z else
    match firstOf (good j z) with
    | some a => r₂ j ((a.1*a.2) • z)*(a.1*a.2)
    | none => r₁ j z
  have r_two {j : Fin k} {z : Name G q} (h : z ∈ D₂ j) : r j z = r₂ j z := ite_eq_left h
  have r_some {j : Fin k} {z : Name G q} {a : G × G} (h : z ∉ D₂ j)
      (e : firstOf (good j z) = some a) :
      r j z = r₂ j ((a.1*a.2) • z)*(a.1*a.2) := by
    simp only [r,ite_eq_right h,e]
  have r_none {j : Fin k} {z : Name G q} (h : z ∉ D₂ j) (e : firstOf (good j z) = none) :
      r j z = r₁ j z := by
    simp only [r,ite_eq_right h,e]
  let A := insert 1 (S ∪ P*S)
  refine ⟨fun j => D₁ j ∪ D₂ j,r,(W₁ ∪ W₂)*A ∪ (R₁*S ∪ R₁),fun j z hz => ?_,fun y z e j => ?_,
    fun X _ f hf => ?_⟩
  · -- the representatives
    by_cases h : z ∈ D₂ j
    · rw [r_two h]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem₂ j z h))
    have hz := hz.resolve_right h
    cases e : firstOf (good j z) with
    | none =>
      rw [r_none h e]
      exact Finset.mem_union_right _ (mem₁ j z hz)
    | some a =>
      rw [r_some h e]
      obtain ⟨-,hp,hs,-,hd,-⟩ := firstOf_some e
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mul_mem_mul (mem₂ j _ hd)
        (Finset.mul_mem_mul hp hs)))
  · -- the window
    have moved {a : G} (ha : a ∈ A) {w : G} (hw : w ∈ W₁ ∪ W₂) : (a • y) w = (a • z) w := by
      rw [Name.move,Name.move]
      exact e _ (Finset.mem_union_left _ (Finset.mul_mem_mul hw ha))
    have one {a : G} (ha : a ∈ A) := win₁ (a • y) (a • z)
      (fun w hw => moved ha (Finset.mem_union_left _ hw)) j
    have two {a : G} (ha : a ∈ A) := win₂ (a • y) (a • z)
      (fun w hw => moved ha (Finset.mem_union_right _ hw)) j
    have hA : (1 : G) ∈ A := Finset.mem_insert_self _ _
    have one1 := one hA
    have two1 := two hA
    rw [one_smul,one_smul] at one1 two1
    have eq : good j y = good j z := by
      funext a
      refine propext (and_iff one1.1 fun hy => and_congr_right fun hp =>
        and_congr_right fun hs => ?_)
      have hs' : a.2 ∈ A := Finset.mem_insert_of_mem (Finset.mem_union_left _ hs)
      have hps : a.1*a.2 ∈ A := Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mul_mem_mul hp hs))
      refine and_iff (one hs').1 fun d => and_congr (two hps).1 ?_
      rw [← (one hs').2 d,← one1.2 hy,
        e _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mul_mem_mul (mem₁ j _ d) hs))),
        e _ (Finset.mem_union_right _ (Finset.mem_union_right _ (mem₁ j _ hy)))]
    refine ⟨or_congr one1.1 two1.1,fun hy => ?_⟩
    by_cases h : y ∈ D₂ j
    · rw [r_two h,r_two (two1.1.mp h)]
      exact two1.2 h
    have h' : z ∉ D₂ j := fun k => h (two1.1.mpr k)
    have hy := hy.resolve_right h
    cases c : firstOf (good j z) with
    | none =>
      rw [r_none h (by rw [eq,c]),r_none h' c]
      exact one1.2 hy
    | some a =>
      rw [r_some h (by rw [eq,c]),r_some h' c]
      obtain ⟨-,hp,hs,-,hd,-⟩ := firstOf_some c
      have hps : a.1*a.2 ∈ A := Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mul_mem_mul hp hs))
      rw [(two hps).2 ((two hps).1.mpr hd)]
  -- the centers
  obtain ⟨cov1,ok1⟩ := act₁ X f (hf.mono sub1)
  obtain ⟨cov2,ok2⟩ := act₂ X f (hf.mono sub2)
  refine ⟨fun x hx => ?_,fun j g hg x hx hy => ?_⟩
  · rcases hx with hx|hx
    · obtain ⟨j,hj⟩ := cov1 x hx
      exact ⟨j,Or.inl hj⟩
    · obtain ⟨j,hj⟩ := cov2 x hx
      exact ⟨j,Or.inr hj⟩
  -- good pairs for `x` are the points `w` in `D₁ j` with the same center, with a move into `D₂ j`
  have to_pair {x w : X} {p : G} (hx : name f x ∈ D₁ j) (hp : p ∈ P) (hw : name f w ∈ D₁ j)
      (hu : name f (p • w) ∈ D₂ j) (c : r₁ j (name f w) • w = r₁ j (name f x) • x) :
      good j (name f x) (p,(r₁ j (name f w))⁻¹*r₁ j (name f x)) := by
    have e : ((r₁ j (name f w))⁻¹*r₁ j (name f x)) • x = w := by
      rw [mul_smul,← c,inv_smul_smul]
    refine ⟨hx,hp,Finset.mul_mem_mul (Finset.inv_mem_inv (mem₁ j _ hw)) (mem₁ j _ hx),?_,?_,?_⟩
    · rw [name_smul,e]
      exact hw
    · rw [name_smul,mul_smul,e]
      exact hu
    · rw [name_smul,e,name_at,name_at,mul_smul,e,c]
  have of_pair {x : X} {a : G × G} (h : good j (name f x) a) :
      name f (a.2 • x) ∈ D₁ j ∧ name f (a.1 • a.2 • x) ∈ D₂ j ∧
        r₁ j (name f (a.2 • x)) • a.2 • x = r₁ j (name f x) • x := by
    obtain ⟨hx,hp,hs,hw,hu,c⟩ := h
    rw [name_smul] at hw hu c
    rw [mul_smul] at hu
    refine ⟨hw,hu,?_⟩
    rw [name_at,name_at] at c
    have m : r₁ j (name f (a.2 • x))*a.2*(r₁ j (name f x))⁻¹ ∈ T := sym_mem
      (Finset.mem_union_right _ (Finset.mul_mem_mul (Finset.mul_mem_mul (mem₁ j _ hw) hs)
        (Finset.inv_mem_inv (mem₁ j _ hx))))
    have := hf.eq m (x := r₁ j (name f x) • x) (by rw [smul_smul,inv_mul_cancel_right]; exact c)
    rwa [smul_smul,inv_mul_cancel_right,mul_smul] at this
  -- the center of such a point `x` is the second center of `p • w`
  have key {x w : X} {p : G} (hx : name f x ∈ D₁ j) (no : name f x ∉ D₂ j) (hp : p ∈ P)
      (hw : name f w ∈ D₁ j) (hu : name f (p • w) ∈ D₂ j)
      (c : r₁ j (name f w) • w = r₁ j (name f x) • x) :
      r j (name f x) • x = r₂ j (name f (p • w)) • p • w := by
    cases e : firstOf (good j (name f x)) with
    | none => exact (firstOf_none e _ (to_pair hx hp hw hu c)).elim
    | some a =>
      have ga := firstOf_some e
      obtain ⟨hw',hu',c'⟩ := of_pair ga
      have hp' : a.1 ∈ P := ga.2.1
      rw [r_some no e,name_smul,mul_smul,mul_smul]
      let g := p*(r₁ j (name f w))⁻¹*r₁ j (name f (a.2 • x))*a.1⁻¹
      have eg : g • a.1 • a.2 • x = p • w := by
        simp only [g,mul_smul,inv_smul_smul]
        rw [c',← c,inv_smul_smul]
      have mg : g ∈ P ∪ P*R₁⁻¹*R₁*P := Finset.mem_union_right _ (Finset.mul_mem_mul
        (Finset.mul_mem_mul (Finset.mul_mem_mul hp (Finset.inv_mem_inv (mem₁ j _ hw)))
          (mem₁ j _ hw')) (symm _ hp'))
      have := ok2 j g mg (a.1 • a.2 • x) hu' (by rw [eg]; exact hu)
      rwa [eg] at this
  have move : g ∈ P ∪ P*R₁⁻¹*R₁*P := Finset.mem_union_left _ hg
  by_cases h1 : name f x ∈ D₂ j
  · by_cases h2 : name f (g • x) ∈ D₂ j
    · rw [r_two h1,r_two h2]
      exact ok2 j g move x h1 h2
    · have hy := hy.resolve_right h2
      have := key hy h2 (symm g hg) hy (by rwa [inv_smul_smul]) rfl
      rw [inv_smul_smul] at this
      rw [r_two h1,this]
  have hx := hx.resolve_right h1
  by_cases h2 : name f (g • x) ∈ D₂ j
  · rw [r_two h2]
    exact key hx h1 hg hx h2 rfl
  have hy := hy.resolve_right h2
  have c := ok1 j g hg x hx hy
  cases e : firstOf (good j (name f x)) with
  | none =>
    have e' : firstOf (good j (name f (g • x))) = none := by
      cases e' : firstOf (good j (name f (g • x))) with
      | none => rfl
      | some a =>
        have ga := firstOf_some e'
        obtain ⟨hw,hu,c'⟩ := of_pair ga
        exact (firstOf_none e _ (to_pair hx ga.2.1 hw hu (c'.trans c.symm))).elim
    rw [r_none h1 e,r_none h2 e']
    exact c
  | some a =>
    have ga := firstOf_some e
    obtain ⟨hw,hu,c'⟩ := of_pair ga
    rw [key hx h1 ga.2.1 hw hu c',key hy h2 ga.2.1 hw hu (c'.trans c)]

/-! ### All subgroups -/

/-- If all subgroups of `G` are finitely generated, there is no infinite increasing chain. -/
theorem subgroup_wf (fg : ∀ B : Subgroup G, Group.FG B) : WellFoundedGT (Subgroup G) := by
  refine wellFoundedGT_iff_monotone_chain_condition.mpr fun a => ?_
  obtain ⟨E,hE⟩ := Subgroup.isMulFG_iff.mp (fg (⨆ n, a n))
  have dir : Directed (· ≤ ·) a := a.monotone.directed_le
  have ex (e : E) : ∃ n, e.val ∈ a n := by
    have : e.val ∈ ⨆ n, a n := hE ▸ Subgroup.subset_closure e.property
    exact (Subgroup.mem_iSup_of_directed dir).mp this
  choose n hn using ex
  refine ⟨Finset.univ.sup n,fun m hm => le_antisymm (a.monotone hm) ?_⟩
  refine (le_iSup a m).trans ?_
  rw [← hE,Subgroup.closure_le]
  exact fun e he => a.monotone (Finset.le_sup (Finset.mem_univ ⟨e,he⟩)) (hn ⟨e,he⟩)

/-- **Theorem 12**, as a statement on rules. -/
theorem all_rules [Countable G] (fg : ∀ B : Subgroup G, Group.FG B) {k : ℕ}
    (h : ∀ K : Subgroup G, Charts (⊤ : Subgroup G) k {(K,K)}) (P : Finset G) :
    ∃ R T : Finset G, Rule k P R T Set.univ := by
  have := subgroup_wf fg
  have main (K : Subgroup G) : ∀ P : Finset G, (∀ g ∈ P, g⁻¹ ∈ P) →
      ∃ R T : Finset G, Rule k P R T {K' | K ≤ K'} := by
    induction K using WellFoundedGT.induction with
    | ind K ih =>
    intro P symm
    obtain ⟨R,T,ch⟩ := h K P fun _ _ => Subgroup.mem_top _
    obtain ⟨F,T,hF⟩ := near ch
    -- add the elements of `F` outside `K` one by one
    have step (E : Finset G) (hE : ∀ e ∈ E, e ∉ K) : ∃ R T : Finset G, Rule k P R T
        ({K' | ∀ g ∈ F, g ∈ K' ↔ g ∈ K} ∪ {K' | K ≤ K' ∧ ∃ e ∈ E, e ∈ K'}) := by
      induction E using Finset.induction_on with
      | empty =>
        refine ⟨R,T,hF.sub ?_⟩
        rintro K' (h|⟨-,e,he,-⟩)
        · exact h
        · exact absurd he (Finset.notMem_empty e)
      | insert e E _ ihE =>
        obtain ⟨R₁,T₁,h₁⟩ := ihE fun a ha => hE a (Finset.mem_insert_of_mem ha)
        have lt : K < K ⊔ Subgroup.zpowers e := by
          refine lt_of_le_of_ne le_sup_left fun eq => hE e (Finset.mem_insert_self _ _) ?_
          rw [eq]
          exact (le_sup_right : Subgroup.zpowers e ≤ _) (Subgroup.mem_zpowers e)
        obtain ⟨R₂,T₂,h₂⟩ := ih _ lt (P ∪ P*R₁⁻¹*R₁*P) (by
          intro g hg
          rcases Finset.mem_union.mp hg with hg|hg
          · exact Finset.mem_union_left _ (symm g hg)
          · obtain ⟨u,hu,b,hb,rfl⟩ := Finset.mem_mul.mp hg
            obtain ⟨v,hv,c,hc,rfl⟩ := Finset.mem_mul.mp hu
            obtain ⟨a,ha,d,hd,rfl⟩ := Finset.mem_mul.mp hv
            refine Finset.mem_union_right _ ?_
            rw [show (a*d*c*b)⁻¹ = b⁻¹*c⁻¹*d⁻¹*a⁻¹ by group]
            exact Finset.mul_mem_mul (Finset.mul_mem_mul (Finset.mul_mem_mul (symm b hb)
              (Finset.inv_mem_inv hc)) (Finset.mem_inv'.mp hd)) (symm a ha))
        obtain ⟨R',T',h'⟩ := merge symm h₁ h₂
        refine ⟨R',T',h'.sub ?_⟩
        rintro K' (hK|⟨le,a,ha,hK⟩)
        · exact Or.inl (Or.inl hK)
        rcases Finset.mem_insert.mp ha with rfl|ha
        · exact Or.inr (sup_le le ((Subgroup.zpowers_le).mpr hK))
        · exact Or.inl (Or.inr ⟨le,a,ha,hK⟩)
    obtain ⟨R',T',h'⟩ := step (F.filter (· ∉ K)) fun e he => (Finset.mem_filter.mp he).2
    refine ⟨R',T',h'.sub fun K' (le : K ≤ K') => ?_⟩
    by_cases ex : ∃ e ∈ F.filter (· ∉ K), e ∈ K'
    · exact Or.inr ⟨le,ex⟩
    · refine Or.inl fun g hg => ⟨fun m => ?_,fun m => le m⟩
      by_contra no
      exact ex ⟨g,Finset.mem_filter.mpr ⟨hg,no⟩,m⟩
  obtain ⟨R,T,hR⟩ := main ⊥ (sym P) (sym_inv P)
  refine ⟨R,T,hR.one,hR.symm,fun q hq => ?_⟩
  obtain ⟨D,r,W,mem,win,act⟩ := hR.rule q hq
  exact ⟨D,r,W,mem,win,fun X _ f hf =>
    ⟨fun x _ => (act X f hf).1 x (bot_le (a := MulAction.stabilizer G x)),
      fun j g hg => (act X f hf).2 j g (sym_mem hg)⟩⟩

/-! ### Charts -/

/-- A rule that covers all points gives a chart that serves all subgroups. Names in none of the sets
`D j` are not valid, and they are put into the first set. -/
theorem Rule.chart {k : ℕ} (pos : 0 < k) {P R T : Finset G} (h : Rule k P R T Set.univ) :
    IsChart (⊤ : Subgroup G) (fun _ : Unit => k) (fun _ => P) (fun _ => insert 1 R)
      (Set.diagonal (Subgroup G)) T := by
  refine ⟨fun _ _ _ => Subgroup.mem_top _,fun _ _ _ => Subgroup.mem_top _,
    fun _ _ => Subgroup.mem_top _,h.one,h.symm,fun q hq => ?_⟩
  obtain ⟨D,r,W,mem,win,act⟩ := h.rule q hq
  let E (j : Fin k) : Set (Name G q) := {z | z ∈ D j ∨ (j = ⟨0,pos⟩ ∧ ∀ i, z ∉ D i)}
  let s (j : Fin k) (z : Name G q) : G := if z ∈ D j then r j z else 1
  refine ⟨fun _ => E,fun _ => s,fun _ j z _ => ?_,⟨fun z => ?_,W,fun _ _ => Subgroup.mem_top _,
    fun y z e _ j => ?_⟩,?_⟩
  · change s j z ∈ _
    by_cases hz : z ∈ D j
    · rw [show s j z = r j z from ite_eq_left hz]
      exact Finset.mem_insert_of_mem (mem j z hz)
    · rw [show s j z = 1 from ite_eq_right hz]
      exact Finset.mem_insert_self _ _
  · by_cases ex : ∃ j, z ∈ D j
    · obtain ⟨j,hj⟩ := ex
      exact ⟨(),j,Or.inl hj⟩
    · exact ⟨(),⟨0,pos⟩,Or.inr ⟨rfl,not_exists.mp ex⟩⟩
  · have a (i : Fin k) := (win y z e i).1
    refine ⟨or_congr (a j) (and_congr_right fun _ => forall_congr' fun i => not_congr (a i)),
      fun _ => ?_⟩
    change s j y = s j z
    by_cases hy : y ∈ D j
    · rw [show s j y = r j y from ite_eq_left hy,show s j z = r j z from ite_eq_left ((a j).mp hy)]
      exact (win y z e j).2 hy
    · rw [show s j y = 1 from ite_eq_right hy,
        show s j z = 1 from ite_eq_right fun k => hy ((a j).mpr k)]
  rintro L K same z hz _ g hg j u v
  obtain rfl : K = L := same.symm
  change z (s j z) = z (s j (g • z) * g)
  -- the action on the cosets of `K`
  obtain ⟨f,det,nz⟩ := valid_point hz
  obtain ⟨cov,ok⟩ := act _ f det
  have inD {x : G ⧸ K} (h : name f x ∈ E j) : name f x ∈ D j := by
    obtain ⟨i,hi⟩ := cov x (Set.mem_univ _)
    exact h.resolve_right fun k => k.2 i hi
  have u' := inD (x := ((1 : G) : G ⧸ K)) (by rw [nz]; exact u)
  have v' := inD (x := g • ((1 : G) : G ⧸ K)) (by rw [← name_smul,nz]; exact v)
  have e := ok j g hg _ u' v'
  rw [← name_smul] at e v'
  rw [nz] at e u' v'
  rw [show s j z = r j z from ite_eq_left u',show s j (g • z) = r j (g • z) from ite_eq_left v']
  have val (v : G) : z v = f (v • ((1 : G) : G ⧸ K)) := by
    conv_lhs => rw [← nz]
    rfl
  rw [val,val,e,mul_smul]

/-- **Theorem 12.** A virtually polycyclic subgroup `H` of a countable group `J` has a number `k`
such that for all finite sets of moves in `H` there are charts in `H` with `k` indices. They serve
all subgroups of `J`. -/
theorem charts {J : Type} [Group J] [Countable J] (H : Subgroup J) (h : VirtuallyPolycyclic H) :
    ∃ k, Charts H k (Set.diagonal (Subgroup J)) := by
  obtain ⟨k,pos,hk⟩ := h.finiteHirsch.charts
  refine ⟨k,fun P hP => ?_⟩
  obtain ⟨R,T,hR⟩ := all_rules h.all_fg hk (P.subtype (· ∈ H))
  have := (hR.chart pos).extend H
  rw [show (P.subtype (· ∈ H)).map (Function.Embedding.subtype _) = P from
    Finset.subtype_map_of_mem hP] at this
  refine ⟨_,_,this.sub fun p hp => ?_⟩
  exact congrArg (Subgroup.subgroupOf · H) (show p.1 = p.2 from hp)

/-- The same for a subgroup of finite Hirsch length, for the subgroups of `J` that meet `H`
trivially. -/
theorem free_charts {J : Type} [Group J] [Countable J] (H : Subgroup J) (h : FiniteHirsch H) :
    ∃ k, Charts H k {p | p.1 = p.2 ∧ p.2 ⊓ H = ⊥} := by
  obtain ⟨k,-,hk⟩ := h.charts
  refine ⟨k,fun P hP => ?_⟩
  obtain ⟨R,T,hR⟩ := hk ⊥ (P.subtype (· ∈ H)) fun _ _ => Subgroup.mem_top _
  have := hR.extend H
  rw [show (P.subtype (· ∈ H)).map (Function.Embedding.subtype _) = P from
    Finset.subtype_map_of_mem hP] at this
  refine ⟨_,_,this.sub ?_⟩
  rintro ⟨K,K'⟩ ⟨same,hK⟩
  obtain rfl : K = K' := same
  have e : K.subgroupOf H = ⊥ := Subgroup.subgroupOf_eq_bot.mpr (disjoint_iff.mpr hK)
  change (K.subgroupOf H,K.subgroupOf H) = (⊥,⊥)
  rw [e]

end PolycyclicQuotients
