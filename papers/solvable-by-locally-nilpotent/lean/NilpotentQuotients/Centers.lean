import NilpotentQuotients.Window
import FiniteSeries.Virtual

/-! # A finite rule for a quotient of polynomial growth

A finitely generated virtually nilpotent group `Q` acts on a set with a coloring that
separates distinct points joined by finitely many tested moves. The number of families
produced here depends on `Q` only. It depends neither on the moves that the families have
to separate, nor on the number of colors, nor on the stabilizers of the action. -/

noncomputable section
namespace NilpotentQuotients.Centers
open scoped Classical Pointwise
open FiniteSeries FiniteSeries.Growth

variable {G : Type} [Group G] {X : Type} [MulAction G X]

/-! ### Balls -/

section Balls
variable {S : Finset G}

theorem ball_mono (one : (1 : G) ∈ S) {m n : ℕ} (h : m ≤ n) : S^m ⊆ S^n :=
  Finset.pow_subset_pow_right one h

theorem ball_one (one : (1 : G) ∈ S) (n : ℕ) : (1 : G) ∈ S^n :=
  ball_mono one (Nat.zero_le n) (by simp)

theorem ball_inv (symm : S⁻¹ = S) (n : ℕ) {g : G} (h : g ∈ S^n) : g⁻¹ ∈ S^n := by
  have e : (S^n)⁻¹ = S^n := by rw [← inv_pow,symm]
  rw [← e]
  exact Finset.inv_mem_inv h

theorem ball_mul {m n : ℕ} {g h : G} (a : g ∈ S^m) (b : h ∈ S^n) : g*h ∈ S^(m+n) := by
  rw [pow_add]
  exact Finset.mul_mem_mul a b

/-- Polynomial growth gives one constant for infinitely many radii. -/
theorem good_radii (one : (1 : G) ∈ S) (h : Poly S) :
    ∃ K : ℕ, ∀ r : ℕ, ∃ s ≥ r, 0 < s ∧ (S^(23*s)).card ≤ K * (S^s).card := by
  obtain ⟨c,d,hc⟩ := h
  refine ⟨23^(d+1),fun r => ?_⟩
  by_contra! no
  let a := r+1
  have grow (i : ℕ) : (23^(d+1))^i ≤ (S^(23^i*a)).card := by
    induction i with
    | zero => simpa using Finset.card_pos.mpr ⟨1,ball_one one _⟩
    | succ i ih =>
      have big : r ≤ 23^i*a :=
        (Nat.le_succ r).trans (Nat.le_mul_of_pos_left _ (by positivity))
      have pos : 0 < 23^i*a := by positivity
      have b := no _ big pos
      rw [show 23^(i+1)*a = 23*(23^i*a) by ring,pow_succ,mul_comm]
      exact (Nat.mul_le_mul_left _ ih).trans b.le
  let i := c*(a+1)^d
  have u : (23^(d+1))^i ≤ c*(a+1)^d*(23^i)^d := by
    refine (grow i).trans ((hc _).trans ?_)
    rw [mul_assoc,← mul_pow]
    gcongr
    have p : 1 ≤ 23^i := Nat.one_le_pow _ _ (by decide)
    calc
      23^i*a+1 ≤ 23^i*a+23^i := Nat.add_le_add_left p _
      _ = (a+1)*23^i := by ring
  have v : (23^(d+1))^i = 23^i*(23^i)^d := by
    rw [← pow_mul,← pow_mul,← pow_add]
    ring_nf
  rw [v] at u
  have w : 23^i ≤ c*(a+1)^d := Nat.le_of_mul_le_mul_right u (by positivity)
  exact absurd (Nat.lt_pow_self (by decide : 1 < 23) (n := i)) (not_lt.mpr w)

/-- Points that are pairwise far apart in one ball of an orbit. The stabilizer may be
any subgroup. -/
theorem packing (one : (1 : G) ∈ S) (symm : S⁻¹ = S) {K s : ℕ}
    (d : (S^(23*s)).card ≤ K * (S^s).card) (x : X) (Z : Finset X)
    (near : ∀ z ∈ Z, ∃ t ∈ S^(10*s), t • x = z)
    (far : ∀ z ∈ Z, ∀ w ∈ Z, ∀ t ∈ S^(4*s), t • z = w → z = w) : Z.card ≤ K := by
  -- representatives covering the ball of radius `22 s` by translates of the ball `2 s`
  let good (F : Finset G) := F ⊆ S^(22*s) ∧
    (↑F : Set G).PairwiseDisjoint fun f => (S^s).image (f * ·)
  have ex : ((S^(22*s)).powerset.filter good).Nonempty :=
    ⟨∅,by simp [good]⟩
  obtain ⟨F,hF,mx⟩ := Finset.exists_max_image _ Finset.card ex
  obtain ⟨-,sub,dis⟩ := Finset.mem_filter.mp hF
  have size : F.card ≤ K := by
    have a : F.card * (S^s).card = (F.biUnion fun f => (S^s).image (f * ·)).card := by
      rw [Finset.card_biUnion dis,Finset.sum_congr rfl
        (fun f _ => Finset.card_image_of_injective _ (mul_right_injective f))]
      simp
    have b : (F.biUnion fun f => (S^s).image (f * ·)) ⊆ S^(23*s) := by
      intro g hg
      obtain ⟨f,hf,hg⟩ := Finset.mem_biUnion.mp hg
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hg
      have := ball_mul (sub hf) ht
      rwa [show 22*s+s = 23*s by ring] at this
    exact Nat.le_of_mul_le_mul_right ((a.le.trans (Finset.card_le_card b)).trans d)
      (Finset.card_pos.mpr ⟨1,ball_one one _⟩)
  have cover : ∀ g ∈ S^(22*s), ∃ f ∈ F, ∃ t ∈ S^(2*s), f*t = g := by
    intro g hg
    by_cases mem : g ∈ F
    · exact ⟨g,mem,1,ball_one one _,mul_one g⟩
    by_contra! no
    have new : good (insert g F) := by
      refine ⟨Finset.insert_subset hg sub,?_⟩
      rw [Finset.coe_insert]
      refine dis.insert fun f hf _ => ?_
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b,hb,e⟩ := Finset.mem_image.mp h2
      refine no f hf (b*a⁻¹) ?_ ?_
      · have := ball_mul hb (ball_inv symm _ ha)
        rwa [← two_mul] at this
      · change f*b = g*a at e
        rw [← mul_assoc,e]
        group
    have := mx _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr new.1,new⟩)
    rw [Finset.card_insert_of_notMem mem] at this
    omega
  let W := (S^(12*s)).image (· • x)
  let A (z : X) := (S^(2*s)).image (· • z)
  have inside : ∀ z ∈ Z, A z ⊆ W := by
    intro z hz w hw
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨u,hu,rfl⟩ := near z hz
    refine Finset.mem_image.mpr ⟨t*u,?_,mul_smul ..⟩
    have := ball_mul ht hu
    rwa [show 2*s+10*s = 12*s by ring] at this
  have apart : (↑Z : Set X).PairwiseDisjoint A := by
    intro z hz w hw ne
    rw [Function.onFun,Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp h1
    obtain ⟨b,hb,e'⟩ := Finset.mem_image.mp h2
    refine ne (far z hz w hw (b⁻¹*a) ?_ ?_)
    · have := ball_mul (ball_inv symm _ hb) ha
      rwa [show 2*s+2*s = 4*s by ring] at this
    · change a • z = v at e
      change b • w = v at e'
      rw [mul_smul,e,← e',inv_smul_smul]
  have each : ∀ z ∈ Z, W.card ≤ F.card * (A z).card := by
    intro z hz
    have s' : W ⊆ (F ×ˢ A z).image fun p => p.1 • p.2 := by
      intro w hw
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨u,hu,rfl⟩ := near z hz
      have m := ball_mul ht (ball_inv symm _ hu)
      rw [show 12*s+10*s = 22*s by ring] at m
      obtain ⟨f,hf,a,ha,e⟩ := cover _ m
      refine Finset.mem_image.mpr ⟨(f,a • u • x),Finset.mem_product.mpr
        ⟨hf,Finset.mem_image_of_mem _ ha⟩,?_⟩
      change f • a • u • x = t • x
      rw [← mul_smul,e,mul_smul,inv_smul_smul]
    exact (Finset.card_le_card s').trans (Finset.card_image_le.trans (by
      rw [Finset.card_product]))
  have pos : 0 < W.card :=
    Finset.card_pos.mpr ⟨x,Finset.mem_image.mpr ⟨1,ball_one one _,one_smul ..⟩⟩
  have total : Z.card * W.card ≤ F.card * W.card := by
    calc
      Z.card * W.card = ∑ _z ∈ Z, W.card := by simp
      _ ≤ ∑ z ∈ Z, F.card * (A z).card := Finset.sum_le_sum each
      _ = F.card * (Z.biUnion A).card := by rw [Finset.card_biUnion apart,Finset.mul_sum]
      _ ≤ F.card * W.card := Nat.mul_le_mul_left _
        (Finset.card_le_card (Finset.biUnion_subset.mpr inside))
  exact (Nat.le_of_mul_le_mul_right total pos).trans size

end Balls

/-! ### Choosing centers -/

section Centers
variable {f : X → ℕ} {B : Finset G}

/-- Go through the colors in order. A point is selected at its turn if no point within
the tested distance has been selected before. -/
def sel (f : X → ℕ) (B : Finset G) : ℕ → X → Prop
  | 0, _ => False
  | i+1, x => sel f B i x ∨ (f x = i ∧ ∀ t ∈ B, ¬ sel f B i (t • x))

theorem sel_mono {i j : ℕ} (h : i ≤ j) {x : X} (s : sel f B i x) : sel f B j x := by
  induction j,h using Nat.le_induction with
  | base => exact s
  | succ j _ ih => exact Or.inl ih

/-- A selected point was selected at the turn of its color. -/
theorem sel_turn {i : ℕ} {x : X} (s : sel f B i x) :
    f x < i ∧ (∀ t ∈ B, ¬ sel f B (f x) (t • x)) := by
  induction i with
  | zero => exact s.elim
  | succ i ih =>
    rcases s with s|⟨e,n⟩
    · exact ⟨(ih s).1.trans (Nat.lt_succ_self i),(ih s).2⟩
    · exact ⟨e ▸ Nat.lt_succ_self _,e ▸ n⟩

theorem sel_early {i : ℕ} {x : X} (s : sel f B i x) : sel f B (f x+1) x :=
  Or.inr ⟨rfl,(sel_turn s).2⟩

theorem sel_hit (one : (1 : G) ∈ B) {q : ℕ} {x : X} (h : f x < q) :
    ∃ t ∈ B, sel f B q (t • x) := by
  by_cases e : ∃ t ∈ B, sel f B (f x) (t • x)
  · obtain ⟨t,ht,s⟩ := e
    exact ⟨t,ht,sel_mono h.le s⟩
  · push Not at e
    exact ⟨1,one,by rw [one_smul]; exact sel_mono h (Or.inr ⟨rfl,e⟩)⟩

/-- Two selected points within the tested distance are equal. -/
theorem sel_far (symm : ∀ t ∈ B, t⁻¹ ∈ B) (sep : ∀ t ∈ B, ∀ x, f (t • x) = f x → t • x = x)
    {i : ℕ} {x : X} {t : G} (ht : t ∈ B) (a : sel f B i x) (b : sel f B i (t • x)) : t • x = x := by
  rcases lt_trichotomy (f (t • x)) (f x) with h|h|h
  · exact ((sel_turn a).2 t ht (sel_mono h (sel_early b))).elim
  · exact sep t ht x h
  · refine ((sel_turn b).2 _ (symm t ht) ?_).elim
    rw [inv_smul_smul]
    exact sel_mono h (sel_early a)

/-- The least number outside a finite set. -/
def mex (A : Finset ℕ) : ℕ := Nat.find A.exists_notMem

theorem mex_notMem (A : Finset ℕ) : mex A ∉ A := Nat.find_spec A.exists_notMem

theorem mex_le (A : Finset ℕ) : mex A ≤ A.card := by
  have h : Finset.range (mex A) ⊆ A := fun i hi =>
    not_not.mp (Nat.find_min A.exists_notMem (Finset.mem_range.mp hi))
  simpa using Finset.card_le_card h

variable {Z : X → Prop} {D : Finset G}

/-- A second coloring, of the centers only. A center takes the first color that no center
within the larger distance has taken before. -/
def tint (f : X → ℕ) (Z : X → Prop) (D : Finset G) : ℕ → X → ℕ
  | 0, _ => 0
  | i+1, x => if f x = i then
      mex ((D.filter fun t => Z (t • x) ∧ f (t • x) < i).image fun t => tint f Z D i (t • x))
    else tint f Z D i x

theorem tint_stable {i : ℕ} {x : X} (h : f x < i) : tint f Z D i x = tint f Z D (f x+1) x := by
  induction i,h using Nat.le_induction with
  | base => rfl
  | succ i h ih => rw [tint,ite_eq_right (by omega),ih]

theorem tint_at {q : ℕ} {x : X} (h : f x < q) : tint f Z D q x =
    mex ((D.filter fun t => Z (t • x) ∧ f (t • x) < f x).image
      fun t => tint f Z D (f x) (t • x)) := by
  rw [tint_stable h,tint,ite_eq_left rfl]

theorem tint_ne {q : ℕ} {x : X} {t : G} (h : f x < q) (ht : t ∈ D) (hz : Z (t • x))
    (l : f (t • x) < f x) : tint f Z D q x ≠ tint f Z D q (t • x) := by
  rw [tint_at h,tint_stable (l.trans h),← tint_stable l]
  intro e
  apply mex_notMem ((D.filter fun t => Z (t • x) ∧ f (t • x) < f x).image
      fun t => tint f Z D (f x) (t • x))
  rw [e]
  exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,hz,l⟩,rfl⟩

/-- Fewer colors than there are centers in the larger ball. -/
theorem tint_lt {q K : ℕ} {x : X} (h : f x < q) (one : (1 : G) ∈ D) (hz : Z x)
    (few : ∀ A : Finset X, (∀ y ∈ A, Z y ∧ ∃ t ∈ D, t • x = y) → A.card ≤ K) :
    tint f Z D q x < K := by
  rw [tint_at h]
  let E := D.filter fun t => Z (t • x) ∧ f (t • x) < f x
  let A := E.image (· • x)
  have a : (E.image fun t => tint f Z D (f x) (t • x)).card ≤ A.card := by
    rw [show (E.image fun t => tint f Z D (f x) (t • x)) = A.image (tint f Z D (f x)) by
      rw [Finset.image_image]; rfl]
    exact Finset.card_image_le
  have b : x ∉ A := by
    intro m
    obtain ⟨t,ht,e⟩ := Finset.mem_image.mp m
    have := (Finset.mem_filter.mp ht).2.2
    rw [show t • x = x from e] at this
    exact lt_irrefl _ this
  have c := few (insert x A) (by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact ⟨hz,1,one,one_smul ..⟩
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hd,hz',-⟩ := Finset.mem_filter.mp ht
      exact ⟨hz',t,hd,rfl⟩)
  rw [Finset.card_insert_of_notMem b] at c
  exact lt_of_le_of_lt ((mex_le _).trans a) (by omega)

/-! Both constructions commute with maps that respect the moves and the colors. -/

variable {Y : Type} [MulAction G Y] {φ : X → Y} {g : Y → ℕ}

theorem sel_map (eq : ∀ (a : G) x, φ (a • x) = a • φ x) (col : ∀ x, g (φ x) = f x)
    (i : ℕ) (x : X) : sel g B i (φ x) ↔ sel f B i x := by
  induction i generalizing x with
  | zero => exact Iff.rfl
  | succ i ih => simp only [sel,col,← eq,ih]

theorem tint_map (eq : ∀ (a : G) x, φ (a • x) = a • φ x) (col : ∀ x, g (φ x) = f x)
    {Z' : Y → Prop} (hz : ∀ x, Z' (φ x) ↔ Z x) (i : ℕ) (x : X) :
    tint g Z' D i (φ x) = tint f Z D i x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => simp only [tint,col,← eq,ih,hz]

theorem reads_sel (f : X → ℕ) (B : Finset G) (i : ℕ) : Reads G f (sel f B i) := by
  induction i with
  | zero => exact ⟨∅,fun _ _ _ => rfl⟩
  | succ i ih =>
    have base : Reads G f f := ⟨{1},fun x y h => by simpa using h 1 (by simp)⟩
    obtain ⟨V,hV⟩ := ih
    obtain ⟨W,hW⟩ := base
    refine ⟨V ∪ W ∪ V*B,fun x y h => ?_⟩
    have a := hV x y fun g hg => h g (by simp [hg])
    have b := hW x y fun g hg => h g (by simp [hg])
    have c : ∀ t ∈ B, sel f B i (t • x) = sel f B i (t • y) := fun t ht => hV _ _ fun g hg => by
      simpa only [mul_smul] using h (g*t) (Finset.mem_union_right _ (Finset.mul_mem_mul hg ht))
    simp only [sel,a,b,eq_iff_iff]
    refine or_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun t ht => ?_))
    rw [c t ht]

theorem reads_tint {f : X → ℕ} {Z : X → Prop} (h : Reads G f Z) (D : Finset G) (i : ℕ) :
    Reads G f (tint f Z D i) := by
  induction i with
  | zero => exact ⟨∅,fun _ _ _ => rfl⟩
  | succ i ih =>
    have base : Reads G f f := ⟨{1},fun x y h => by simpa using h 1 (by simp)⟩
    obtain ⟨V,hV⟩ := ih
    obtain ⟨W,hW⟩ := base
    obtain ⟨U,hU⟩ := h
    refine ⟨V ∪ W ∪ (V ∪ W ∪ U)*D,fun x y h => ?_⟩
    have a := hV x y fun g hg => h g (by simp [hg])
    have b := hW x y fun g hg => h g (by simp [hg])
    have m {R : Finset G} (hR : R ⊆ V ∪ W ∪ U) (t) (ht : t ∈ D) :
        ∀ g ∈ R, f (g • t • x) = f (g • t • y) := fun g hg => by
      simpa only [mul_smul] using h (g*t) (Finset.mem_union_right _
        (Finset.mul_mem_mul (hR hg) ht))
    have c := fun t ht => hV (t • x) (t • y) (m (fun _ hg => by simp [hg]) t ht)
    have d := fun t ht => hW (t • x) (t • y) (m (fun _ hg => by simp [hg]) t ht)
    have e := fun t ht => hU (t • x) (t • y) (m (fun _ hg => by simp [hg]) t ht)
    simp only [tint,b]
    split
    · congr 1
      rw [Finset.filter_congr (fun t ht => by rw [d t ht,e t ht])]
      refine Finset.image_congr fun t ht => ?_
      exact c t (Finset.mem_filter.mp ht).1
    · exact a

end Centers

/-! ### The rule -/

/-- Colorings of the group itself, with right translation. -/
def Name (Q : Type) := Q → ℕ

namespace Name
variable {Q : Type} [Group Q]

instance : MulAction Q (Name Q) where
  smul g p := fun v => p (v*g)
  one_smul p := funext fun v => congrArg p (mul_one v)
  mul_smul g h p := funext fun v => congrArg p (mul_assoc v g h).symm

def see (p : Name Q) : ℕ := p 1

/-- The colors along the orbit of `x`. -/
def of {X : Type} [MulAction Q X] (f : X → ℕ) (x : X) : Name Q := fun v => f (v • x)

theorem of_smul {X : Type} [MulAction Q X] (f : X → ℕ) (g : Q) (x : X) :
    of (Q := Q) f (g • x) = g • of f x := funext fun v => congrArg f (mul_smul v g x).symm

theorem see_of {X : Type} [MulAction Q X] (f : X → ℕ) (x : X) : see (of (Q := Q) f x) = f x :=
  congrArg f (one_smul Q x)

end Name

/-- `k` families with representatives, computed from the colors on a finite window.
The families cover every orbit. If the coloring separates distinct points joined by a move
in `T`, then two points of one family joined by a move in `P` have the same representative. -/
structure Rule (Q : Type) [Group Q] (k : ℕ) (P R T : Finset Q) (q : ℕ) where
  dom : Fin k → Name Q → Prop
  rep : Fin k → Name Q → Q
  dom_reads : ∀ j, Reads Q Name.see (dom j)
  rep_reads : ∀ j, Reads Q Name.see (rep j)
  cover : ∀ p, ∃ j, dom j p
  mem : ∀ j p, rep j p ∈ R
  same : ∀ (X : Type) [MulAction Q X] (f : X → ℕ), (∀ x, f x < q) →
    (∀ s ∈ T, ∀ x, f (s • x) = f x → s • x = x) → ∀ j x, ∀ g ∈ P,
      dom j (Name.of f x) → dom j (Name.of f (g • x)) →
        rep j (Name.of f x) • x = rep j (Name.of f (g • x)) • g • x

theorem rule_of_poly {Q : Type} [Group Q] {S : Finset Q} (one : (1 : Q) ∈ S) (symm : S⁻¹ = S)
    (gen : ∀ g : Q, ∃ n, g ∈ S^n) (poly : Poly S) :
    ∃ k : ℕ, ∀ P : Finset Q, ∃ R T : Finset Q, 1 ∈ T ∧ (∀ s ∈ T, s⁻¹ ∈ T) ∧
      ∀ q, Nonempty (Rule Q k P R T q) := by
  obtain ⟨K,hK⟩ := good_radii one poly
  refine ⟨K+1,fun P => ?_⟩
  obtain ⟨r,hr⟩ : ∃ r, P ⊆ S^r := by
    choose n hn using gen
    exact ⟨P.sup n,fun g hg => ball_mono one (Finset.le_sup hg) (hn g)⟩
  obtain ⟨s,hs,-,d⟩ := hK r
  let B := S^(4*s)
  let D := S^(10*s)
  have oB : (1 : Q) ∈ B := ball_one one _
  have oD : (1 : Q) ∈ D := ball_one one _
  refine ⟨B,D,oD,fun _ h => ball_inv symm _ h,fun q => ?_⟩
  -- the construction on the space of all names
  let Z (p : Name Q) := sel Name.see B q p
  let a (p : Name Q) := tint Name.see Z D q p
  let good (j : ℕ) (p : Name Q) (t : B) := Z (t.val • p) ∧ a (t.val • p) = j
  let dom (j : Fin (K+1)) (p : Name Q) :=
    if j.val = K then ¬ ∃ i < K, ∃ t, good i p t else ∃ t, good j p t
  let pick (u : B → Prop) : Q := if h : ∃ t, u t then h.choose.val else 1
  have pick_eq {u : B → Prop} (h : ∃ t, u t) : pick u = h.choose.val :=
    dite_eq_left_of_eq_true (eq_true h)
  let rep (j : Fin (K+1)) (p : Name Q) : Q := pick (good j p)
  have rZ : Reads Q Name.see Z := reads_sel _ _ _
  have ra : Reads Q Name.see a := reads_tint rZ _ _
  have rg (j) : Reads Q Name.see (good j) := by
    obtain ⟨V,hV⟩ := rZ
    obtain ⟨W,hW⟩ := ra
    refine ⟨(V ∪ W)*B,fun x y h => funext fun t => ?_⟩
    have m {R : Finset Q} (hR : R ⊆ V ∪ W) : ∀ g ∈ R,
        Name.see (g • t.val • x) = Name.see (g • t.val • y) := fun g hg => by
      simpa only [mul_smul] using h (g*t.val) (Finset.mul_mem_mul (hR hg) t.property)
    simp only [good,hV _ _ (m Finset.subset_union_left),hW _ _ (m Finset.subset_union_right)]
  refine ⟨{
    dom := dom
    rep := rep
    dom_reads := fun j => ?_
    rep_reads := fun j => ?_
    cover := fun p => ?_
    mem := fun j p => ?_
    same := ?_ }⟩
  · have rs : Reads Q Name.see fun p (i : Fin (K+1)) => good i p := Reads.pi fun i => rg i
    obtain ⟨V,hV⟩ := rs
    refine ⟨V,fun x y h => ?_⟩
    have e (i : ℕ) (hi : i < K+1) : good i x = good i y := congrFun (hV x y h) ⟨i,hi⟩
    simp only [dom]
    split
    · refine congrArg Not (propext (exists_congr fun i => and_congr_right fun hi => ?_))
      rw [e i (by omega)]
    · rw [e j j.isLt]
  · exact (rg j).comp pick
  · by_cases h : ∃ i < K, ∃ t, good i p t
    · obtain ⟨i,hi,t⟩ := h
      exact ⟨⟨i,by omega⟩,by simpa only [dom,ite_eq_right (show ¬ i = K by omega)] using t⟩
    · exact ⟨Fin.last K,by simpa only [dom,Fin.val_last,ite_true] using h⟩
  · by_cases h : ∃ t, good j p t
    · rw [show rep j p = h.choose.val from pick_eq h]
      exact h.choose.property
    · rw [show rep j p = 1 from dite_eq_right_of_eq_false (eq_false h)]
      exact oB
  · intro X _ f hf sep j x g hg u v
    -- the same construction on the given set
    let Z' (x : X) := sel f B q x
    let a' (x : X) := tint f Z' D q x
    have zm (y : X) : Z (Name.of f y) ↔ Z' y :=
      sel_map (φ := Name.of f) (Name.of_smul f) (Name.see_of f) q y
    have am (y : X) : a (Name.of f y) = a' y :=
      tint_map (φ := Name.of f) (Name.of_smul f) (Name.see_of f) zm q y
    have gm (i : ℕ) (y : X) (t : B) : good i (Name.of f y) t ↔
        Z' (t.val • y) ∧ a' (t.val • y) = i := by
      simp only [good,← Name.of_smul,zm,am]
    have sB : B ⊆ D := ball_mono one (by omega)
    have far {y z : X} (hy : Z' y) (hz : Z' z) {t : Q} (ht : t ∈ B) (e : t • y = z) : y = z := by
      rw [← e] at hz ⊢
      exact (sel_far (fun _ h => ball_inv symm _ h)
        (fun t ht => sep t (sB ht)) ht hy hz).symm
    have low (y : X) (hy : Z' y) : a' y < K := by
      refine tint_lt (hf y) oD hy fun A hA => ?_
      exact packing one symm d y A (fun z hz => (hA z hz).2)
        (fun z hz w hw t ht e => far (hA z hz).1 (hA w hw).1 ht e)
    have found (y : X) : ∃ i < K, ∃ t, good i (Name.of f y) t := by
      obtain ⟨t,ht,h⟩ := sel_hit oB (hf y)
      exact ⟨_,low _ h,⟨t,ht⟩,(gm _ _ _).mpr ⟨h,rfl⟩⟩
    have ne : ¬ j.val = K := by
      intro e
      exact (by simpa only [dom,ite_eq_left e] using u : ¬ _) (found x)
    have u' : ∃ t, good j (Name.of f x) t := by simpa only [dom,ite_eq_right ne] using u
    have v' : ∃ t, good j (Name.of f (g • x)) t := by simpa only [dom,ite_eq_right ne] using v
    rw [show rep j (Name.of f x) = u'.choose.val from pick_eq u',
      show rep j (Name.of f (g • x)) = v'.choose.val from pick_eq v']
    obtain ⟨z1,c1⟩ := (gm _ _ _).mp u'.choose_spec
    obtain ⟨z2,c2⟩ := (gm _ _ _).mp v'.choose_spec
    generalize u'.choose = t at z1 c1 ⊢
    generalize v'.choose = w at z2 c2 ⊢
    let y := t.val • x
    let h := w.val*g*t.val⁻¹
    have e : h • y = w.val • g • x := by simp [h,y,mul_smul]
    have m : h ∈ D := by
      have := ball_mul (ball_mul w.property (ball_mono one hs (hr hg)))
        (ball_inv symm _ t.property)
      exact ball_mono one (by omega) this
    rw [← e] at z2 c2 ⊢
    rcases lt_trichotomy (f (h • y)) (f y) with l|l|l
    · exact (tint_ne (hf y) m z2 l (c1.trans c2.symm)).elim
    · exact (sep h m y l).symm
    · have back : h⁻¹ • h • y = y := inv_smul_smul h y
      refine (tint_ne (f := f) (Z := Z') (D := D) (t := h⁻¹) (hf (h • y))
        (ball_inv symm _ m) (by rwa [back]) (by rwa [back]) ?_).elim
      rw [back]
      exact c2.trans c1.symm

/-- The rule for a finitely generated virtually nilpotent group. -/
theorem rule {Q : Type} [Group Q] [Group.FG Q] (h : Group.IsVirtuallyNilpotent Q) :
    ∃ k : ℕ, ∀ P : Finset Q, ∃ R T : Finset Q, 1 ∈ T ∧ (∀ s ∈ T, s⁻¹ ∈ T) ∧
      ∀ q, Nonempty (Rule Q k P R T q) := by
  obtain ⟨U₀,hU,fin⟩ := Group.fg_iff.mp ‹Group.FG Q›
  let U := fin.toFinset
  let S := insert 1 (U ∪ U⁻¹)
  have one : (1 : Q) ∈ S := Finset.mem_insert_self _ _
  have symm : S⁻¹ = S := by
    ext g
    simp only [S,Finset.mem_inv',Finset.mem_insert,Finset.mem_union,inv_eq_one,inv_inv]
    tauto
  refine rule_of_poly one symm ?_ (virtual S h)
  intro g
  have hg : g ∈ Subgroup.closure U₀ := hU ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨1,by
      rw [pow_one]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (fin.mem_toFinset.mpr hx))⟩
  | one => exact ⟨0,by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    exact ⟨m+n,ball_mul hm hn⟩
  | inv x _ hx =>
    obtain ⟨m,hm⟩ := hx
    exact ⟨m,ball_inv symm _ hm⟩

/-- The same rule in the form in which the induction uses it. Names are now colorings of a larger
group `J`. The rule belongs to a finitely generated virtually nilpotent subgroup `H`. It handles
the tests `P ⊆ H`, reads letters in `H` only and works for the cosets of every subgroup `K`
of `J`. -/
theorem chart {J : Type} [Group J] (H : Subgroup J) [Group.FG H]
    (h : Group.IsVirtuallyNilpotent H) : ∃ k : ℕ, ∀ P : Finset J, (∀ g ∈ P, g ∈ H) →
      ∃ R T : Finset J, (∀ g ∈ R, g ∈ H) ∧ (∀ g ∈ T, g ∈ H) ∧ 1 ∈ T ∧ (∀ s ∈ T, s⁻¹ ∈ T) ∧
      ∀ q, ∃ (dom : Fin k → Name J → Prop) (rep : Fin k → Name J → J) (V : Finset J),
        (∀ g ∈ V, g ∈ H) ∧
        (∀ y z : Name J, (∀ v ∈ V, y v = z v) → ∀ j, (dom j y ↔ dom j z) ∧ rep j y = rep j z) ∧
        (∀ z, ∃ j, dom j z) ∧ (∀ j z, rep j z ∈ R) ∧
        ∀ (K : Subgroup J) (z : Name J), (∀ v, z v < q) →
          (∀ v w, v⁻¹*w ∈ K → z v = z w) →
          (∀ s ∈ T, ∀ v, z v = z (s*v) → v⁻¹*(s*v) ∈ K) →
          ∀ j, ∀ g ∈ P, dom j z → dom j (g • z) → (rep j z)⁻¹ * (rep j (g • z) * g) ∈ K := by
  obtain ⟨k,hk⟩ := rule h
  refine ⟨k,fun P hP => ?_⟩
  obtain ⟨R,T,one,symm,hq⟩ := hk (P.subtype (· ∈ H))
  let e : H ↪ J := Function.Embedding.subtype _
  refine ⟨R.map e,T.map e,?_,?_,?_,?_,fun q => ?_⟩
  · intro g hg
    obtain ⟨a,-,rfl⟩ := Finset.mem_map.mp hg
    exact a.property
  · intro g hg
    obtain ⟨a,-,rfl⟩ := Finset.mem_map.mp hg
    exact a.property
  · exact Finset.mem_map.mpr ⟨1,one,rfl⟩
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hg
    exact Finset.mem_map.mpr ⟨a⁻¹,symm a ha,rfl⟩
  obtain ⟨a⟩ := hq q
  let cut (z : Name J) : Name H := fun v => z v.val
  have reads : Reads H Name.see fun p (j : Fin k) => (a.dom j p,a.rep j p) := by
    refine Reads.pi fun j => ?_
    obtain ⟨V,hV⟩ := a.dom_reads j
    obtain ⟨W,hW⟩ := a.rep_reads j
    exact ⟨V ∪ W,fun x y h => Prod.ext (hV x y fun g hg => h g (Finset.mem_union_left _ hg))
      (hW x y fun g hg => h g (Finset.mem_union_right _ hg))⟩
  obtain ⟨V,hV⟩ := reads
  refine ⟨fun j z => a.dom j (cut z),fun j z => (a.rep j (cut z)).val,V.map e,?_,?_,
    fun z => a.cover _,fun j z => Finset.mem_map.mpr ⟨_,a.mem _ _,rfl⟩,?_⟩
  · intro g hg
    obtain ⟨a,-,rfl⟩ := Finset.mem_map.mp hg
    exact a.property
  · intro y z eq j
    have c := congrFun (hV (cut y) (cut z) fun g hg => by
      change y (1*g.val) = z (1*g.val)
      rw [one_mul]
      exact eq _ (Finset.mem_map.mpr ⟨g,hg,rfl⟩)) j
    obtain ⟨c1,c2⟩ := Prod.mk.inj c
    exact ⟨Eq.to_iff c1,congrArg Subtype.val c2⟩
  intro K z hz coset detect j g hg u v
  let f : J ⧸ K → ℕ := Quotient.lift z fun v w r => coset v w (QuotientGroup.leftRel_apply.mp r)
  have fz (v : J) : f (v : J ⧸ K) = z v := rfl
  let g' : H := ⟨g,hP g hg⟩
  have of1 : Name.of (Q := H) f ((1 : J) : J ⧸ K) = cut z := by
    funext v
    change f ((v.val*1 : J) : J ⧸ K) = z v.val
    rw [mul_one,fz]
  have ofg : Name.of (Q := H) f (g' • ((1 : J) : J ⧸ K)) = cut (g • z) := by
    rw [Name.of_smul,of1]
    rfl
  have s := a.same (J ⧸ K) f (fun x => QuotientGroup.induction_on x hz) (by
    intro s hs x
    induction x using QuotientGroup.induction_on with
    | H v =>
      intro eq
      have := detect s.val (Finset.mem_map.mpr ⟨s,hs,rfl⟩) v eq.symm
      exact (QuotientGroup.eq.mpr this).symm) j ((1 : J) : J ⧸ K) g'
    (Finset.mem_subtype.mpr hg) (by rw [of1]; exact u) (by rw [ofg]; exact v)
  rw [of1,ofg] at s
  have t : (((a.rep j (cut z)).val*1 : J) : J ⧸ K) =
    (((a.rep j (cut (g • z))).val*(g*1) : J) : J ⧸ K) := s
  simpa only [mul_one] using QuotientGroup.eq.mp t

end NilpotentQuotients.Centers
