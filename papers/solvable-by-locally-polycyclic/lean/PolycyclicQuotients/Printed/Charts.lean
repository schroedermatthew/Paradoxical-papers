import PolycyclicQuotients.Rules
import PolycyclicQuotients.Printed.Introduction

/-! # Sections 3 and 4: names, charts and tractable normal subgroups

Each numbered result has one theorem here, stated as in the paper. The statement that a map `u` is
computed from `f` is `Reads Γ f u`: there is a finite set `W` such that `u x = u y` whenever
`f (w • x) = f (w • y)` for all `w ∈ W`. A chart is a term of `IsChart`, which is defined in
`PolycyclicQuotients/Charts.lean`. -/

noncomputable section
namespace PolycyclicQuotients.Printed
open FiniteSeries FiniteSeries.Paint Factors MetabelianHyperfinite PaletteWord
open LocalHirschHyperfinite.FiniteNeighborColoring
open SolvableHyperfinite.Charts (Name Valid Kernel Colors Suffices band)
open scoped Classical Pointwise

/-! ### Section 3.1 -/

section Names
variable {Q : Type} [Group Q]

/-- The action of `Q` on names. -/
theorem name_smul {q : ℕ} (g : Q) (z : Name Q q) (v : Q) : (g • z) v = z (v*g) := rfl

/-- The definition of a name that is valid for the pair `(L,K)` and `T`. In the paper `L` is
contained in `K`. -/
theorem valid_iff {q : ℕ} (L K : Subgroup Q) (T : Finset Q) (z : Name Q q) : Valid L K T z ↔
    (∀ v w : Q, v⁻¹*w ∈ L → z v = z w) ∧
      ∀ t ∈ T, ∀ v : Q, v⁻¹*(t*v) ∉ K → z (t*v) ≠ z v := by
  refine ⟨fun h => ⟨fun v w => h.coset (v := v) (w := w),
    fun t ht v no e => no (h.detect ht v e.symm)⟩,fun h => ⟨fun v w => h.1 v w,fun t ht v e => ?_⟩⟩
  by_contra no
  exact h.2 t ht v no e.symm

/-- The definition of a coloring that detects `T`. -/
theorem detects_iff {Y : Type} [MulAction Q Y] {q : ℕ} (f : Y → Fin q) (T : Finset Q) :
    Detects f T ↔ ∀ t ∈ T, ∀ y, t • y ≠ y → f (t • y) ≠ f y := Iff.rfl

/-- **Names of points.** The name of `y` has the value `f (v • y)` at `v`, and the name of `g • y`
is `g` applied to the name of `y`. If `f` detects `T`, then the name of `y` is valid for the
stabilizer of `y` and `T`. -/
theorem names_of_points {Y : Type} [MulAction Q Y] {q : ℕ} (f : Y → Fin q) :
    (∀ y v, (name f y : Name Q q) v = f (v • y)) ∧
    (∀ (g : Q) y, (name f (g • y) : Name Q q) = g • name f y) ∧
    ∀ T : Finset Q, Detects f T →
      ∀ y, Valid (MulAction.stabilizer Q y) (MulAction.stabilizer Q y) T (name f y) :=
  ⟨fun _ _ => rfl,fun g y => (PolycyclicQuotients.name_smul f g y).symm,
    fun _ h y => valid_name h y⟩

/-- Every valid name for `K` and `T` is the name of the point `K` of `Q/K`, whose stabilizer is `K`,
for a coloring that detects `T`. -/
theorem names_from_cosets {q : ℕ} (K : Subgroup Q) (T : Finset Q) (z : Name Q q)
    (h : Valid K K T z) : MulAction.stabilizer Q ((1 : Q) : Q ⧸ K) = K ∧
      ∃ f : Q ⧸ K → Fin q, Detects f T ∧ name f ((1 : Q) : Q ⧸ K) = z :=
  ⟨MulAction.stabilizer_quotient K,valid_point h⟩

/-- **Extending names.** -/
theorem extend_names [Countable Q] {q : ℕ} (L K : Subgroup Q) (le : L ≤ K) (B U : Finset Q)
    (symm : ∀ s ∈ B, s⁻¹ ∈ B) (more : B.card < q) (z : Name Q q)
    (coset : ∀ v ∈ U ∪ B*U, ∀ w ∈ U ∪ B*U, v⁻¹*w ∈ L → z v = z w)
    (detect : ∀ s ∈ B, ∀ v ∈ U, v⁻¹*(s*v) ∉ K → z (s*v) ≠ z v) :
    ∃ z' : Name Q q, Valid L K B z' ∧ ∀ v ∈ U, z' v = z v := by
  refine SolvableHyperfinite.Charts.extend_one le symm more U (U ∪ B*U) Finset.subset_union_left
    Finset.subset_union_right z coset fun s hs v hv e => ?_
  by_contra no
  exact detect s hs v hv no e.symm

end Names

/-! ### Section 3.2 -/

section Charts
variable {Q I : Type} [Group Q] {H : Subgroup Q} {c : I → ℕ} {P R : I → Finset Q}
  {M : Set (Subgroup Q × Subgroup Q)} {T : Finset Q}

/-- The remark on (2). Let `z` be valid for the pair `(K,K)` and `T`, and let `T` contain
`w * g * v⁻¹`. Then `z` has the same value at `v` and at `w * g` if and only if `v⁻¹ * w * g` lies
in `K`. -/
theorem same_center {q : ℕ} {K : Subgroup Q} {z : Name Q q} (hz : Valid K K T z)
    {v w g : Q} (h : w*g*v⁻¹ ∈ T) : z v = z (w*g) ↔ v⁻¹*w*g ∈ K := by
  rw [mul_assoc]
  exact ⟨coset_of_eq hz h,fun m => hz.coset m⟩

/-- **Changes of a chart.** The set of pairs can be made smaller. -/
theorem chart_smaller (h : IsChart H c P R M T) {M' : Set (Subgroup Q × Subgroup Q)}
    (s : M' ⊆ M) : IsChart H c P R M' T := h.sub s

/-- The set of tests can be made larger. -/
theorem chart_tests (h : IsChart H c P R M T) {T' : Finset Q} (s : T ⊆ T')
    (hT : ∀ g ∈ T', g ∈ H) (symm : ∀ t ∈ T', t⁻¹ ∈ T') : IsChart H c P R M T' := h.more s hT symm

/-- Types with the moves `P₀` can be joined into one type, with the union of their representatives,
and empty sets can be added. -/
theorem chart_join [Fintype I] {P₀ : Finset Q} (h : IsChart H c (fun _ => P₀) R M T)
    (hH : ∀ g ∈ P₀, g ∈ H) {k : ℕ} (hk : ∑ i, c i ≤ k) :
    IsChart H (fun _ : Unit => k) (fun _ => P₀) (fun _ => Finset.univ.biUnion R) M T :=
  h.join hH (fun _ => le_rfl) hk

/-- A chart for names on the subgroup `H` gives a chart in `H` for names on `Q`. It serves all
pairs `(L,K)` for which `(L ∩ H,K ∩ H)` belongs to the old set of pairs. -/
theorem chart_restrict (H : Subgroup Q) {P R : I → Finset H} {M : Set (Subgroup H × Subgroup H)}
    {T : Finset H} (h : IsChart (⊤ : Subgroup H) c P R M T) :
    ∃ (R' : I → Finset Q) (T' : Finset Q), IsChart H c (fun i => (P i).image Subtype.val) R'
      {p | (p.1.subgroupOf H,p.2.subgroupOf H) ∈ M} T' := by
  have e : (fun i => (P i).image Subtype.val) =
      fun i => (P i).map (Function.Embedding.subtype (· ∈ H)) :=
    funext fun i => by ext g; simp
  rw [e]
  exact ⟨_,_,h.extend H⟩

end Charts

/-! ### Section 4.1 -/

/-- The definition of a map `u` that is computed from `f`. -/
theorem reads_iff {Γ X Y Z : Type} [Group Γ] [MulAction Γ X] (f : X → Y) (u : X → Z) :
    Reads Γ f u ↔ ∃ W : Finset Γ, ∀ x y, (∀ w ∈ W, f (w • x) = f (w • y)) → u x = u y := Iff.rfl

/-- `IsWord B r t` says that `t` is a product of at most `r` elements of `B`. -/
theorem word_iff {Γ : Type} [Group Γ] (B : Finset Γ) (r : ℕ) (t : Γ) : IsWord B r t ↔
    ∃ w : List Γ, w.length ≤ r ∧ (∀ s ∈ w, s ∈ B) ∧ w.prod = t := Iff.rfl

/-- The number `β(p) = (2 w(p))^b` with `w(p) = ⌈log₂ p⌉ + 1`. -/
def beta (b p : ℕ) : ℕ := (2*(Nat.clog 2 p + 1))^b

/-- The number `ρ(b,p) = β(β(β(β(p)))) + 4`. -/
def rho (b p : ℕ) : ℕ := beta b (beta b (beta b (beta b p))) + 4

/-- The number `localRadius b p` of RayjunWang's proof is `ρ(b,p)`. -/
theorem rho_eq (b p : ℕ) : localRadius b p = rho b p := by
  have e (m : ℕ) : bitPalette b m = beta b m := by rw [bitPalette,beta,binaryWidth,Nat.mul_comm]
  simp only [localRadius,compressedRadius,rho,e]

section Colors
variable {Γ X : Type} [Group Γ] [MulAction Γ X]

/-- **Shorter colors**, with (3). One rule turns every coloring `c` with `p` colors into a coloring
`c'` with `|B| + 1` colors. Its value at `x` depends only on the values of `c` at the points `t • x`
for the products `t` of at most `ρ(|B|,p)` elements of `B`. -/
theorem shorter_colors (B : Finset Γ) (symm : ∀ s ∈ B, s⁻¹ ∈ B) (p : ℕ) :
    ∃ rule : (Γ → Fin p) → Fin (B.card+1),
      (∀ u v : Γ → Fin p, (∀ t, IsWord B (rho B.card p) t → u t = v t) → rule u = rule v) ∧
      ∀ (c : X → Fin p) (x : X), ∀ s ∈ B, c (s • x) ≠ c x →
        rule (fun t => c (t • s • x)) ≠ rule fun t => c (t • x) := by
  refine ⟨fun u => layerNormalize B u 1,fun u v h => ?_,fun c x s hs ne => ?_⟩
  · refine layerNormalize_agree B u v 1 1 fun t ht => ?_
    rw [mul_one]
    exact h t (rho_eq _ _ ▸ (PaletteWord.mem_ball _ _ _).mp ht)
  · have h := SolvableHyperfinite.Charts.layer_ne B symm (q := fun t => c (t • x)) (v := 1) hs
      (by simpa only [one_smul,mul_one] using ne.symm)
    have e := layerNormalize_right_mul B (fun t => c (t • x)) 1 s
    rw [one_mul] at e
    rw [mul_one,← e] at h
    simpa only [mul_smul] using h.symm

end Colors

/-! ### Section 4.2 -/

variable {Γ : Type} [Group Γ]

/-- The group `A_r` is generated by the elements of `A` of length at most `r`. -/
theorem band_eq (A : Subgroup Γ) (L : ProperIntegerLength Γ) (r : ℕ) :
    band A L r = Subgroup.closure {g | g ∈ A ∧ L.len g ≤ r} := by
  have mem {g : Γ} : g ∈ band A L r ↔ ∃ n, IsWord (generators A L r) n g := Iff.rfl
  refine le_antisymm (fun g hg => ?_) ((Subgroup.closure_le _).mpr fun g hg => ?_)
  · obtain ⟨n,h⟩ := mem.mp hg
    exact word_mem_subgroup _
      (fun x hx => Subgroup.subset_closure ((mem_generators _ _ _ x).mp hx)) h
  · exact mem.mpr ⟨1,[g],by simp,by simpa using hg,by simp⟩

/-- **(4)**. -/
theorem equation4 (A : Subgroup Γ) [A.Normal] (L : ProperIntegerLength Γ) (r : ℕ) (g a : Γ)
    (h : a ∈ band A L r) : g*a*g⁻¹ ∈ band A L (r+2*L.len g) := by
  rw [band_eq] at h ⊢
  induction h using Subgroup.closure_induction with
  | mem a ha =>
    refine Subgroup.subset_closure ⟨Subgroup.Normal.conj_mem a ha.1 g,?_⟩
    have b := ha.2
    have c := L.len_mul (g*a) g⁻¹
    have d := L.len_mul g a
    rw [L.len_inv] at c
    omega
  | one => simp
  | mul a b _ _ ia ib => simpa [mul_assoc] using mul_mem ia ib
  | inv a _ ia => simpa [mul_assoc] using inv_mem ia

/-- The definition of a length. -/
theorem length_iff (len : Γ → ℕ) : (∃ L : ProperIntegerLength Γ, L.len = len) ↔
    len 1 = 0 ∧ (∀ g, len g⁻¹ = len g) ∧ (∀ g h, len (g*h) ≤ len g + len h) ∧
      ∃ C : ℕ, ∀ r : ℕ, {g | len g ≤ r}.encard ≤ C^(r+1) := by
  constructor
  · rintro ⟨L,rfl⟩
    obtain ⟨C,-,h⟩ := L.exponential_ball
    exact ⟨L.len_one,L.len_inv,L.len_mul,C,h⟩
  · rintro ⟨one,inv,mul,C,h⟩
    have fin (r : ℕ) : {g | len g ≤ r}.Finite := Set.finite_of_encard_le_coe (k := C^(r+1)) (by
      simpa using h r)
    refine ⟨⟨len,one,inv,mul,fin,C+1,by omega,fun r => (h r).trans ?_⟩,rfl⟩
    exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ C) (r+1)

/-- A length exists on every countable group. -/
theorem length_exists (Γ : Type) [Group Γ] [Countable Γ] : Nonempty (ProperIntegerLength Γ) :=
  ⟨ProperIntegerLength.ofCountable Γ⟩

/-- **(K1)** for the subgroup `D` of `A` with the number `k`. The map `r' j` matters on the set
`Z j` only. -/
def K1 (A D : Subgroup Γ) (k : ℕ) : Prop :=
  ∀ P S : Finset Γ, (∀ g ∈ P, g ∈ D) →
    ∃ L L' : Finset Γ, (∀ g ∈ L, g ∈ D) ∧ (∀ g ∈ L', g ∈ A) ∧
      ∀ (X : Type) [MulAction Γ X] (Y : Type) [Finite Y] (f : X → Y),
        ∃ (r : X → Γ) (Z : Fin k → X → Prop) (r' : Fin k → X → Γ),
          Reads Γ f r ∧ (∀ j, Reads Γ f (Z j)) ∧ (∀ j, Reads Γ f (r' j)) ∧
          (∀ x, r x ∈ L) ∧ (∀ j x, Z j x → r' j x ∈ L') ∧
          (∀ g ∈ P, ∀ x, (∀ j, ¬ Z j x ∧ ¬ Z j (g • x)) →
            f (r x • x) = f (r (g • x) • g • x)) ∧
          ∀ j, ∀ s ∈ S, ∀ x, Z j x → Z j (s • x) →
            f (r' j x • x) = f (r' j (s • x) • s • x)

/-- **(5)** for the coloring `q`, the finite sets `E` and `V` and the element `g`. -/
def Explains {X Y : Type} [MulAction Γ X] {p : ℕ} (f : X → Y) (E V : Finset Γ) (q : X → Fin p)
    (g : Γ) : Prop :=
  ∀ x, q (g • x) = q x → ∃ e ∈ E, ∀ v ∈ V, f (v • g • x) = f (v • e • x)

/-- **(K2)**. -/
def K2 (A : Subgroup Γ) : Prop :=
  ∀ (L : ProperIntegerLength Γ) (S : Finset Γ), (∀ s ∈ S, s⁻¹ ∈ S) → ∀ b c : ℕ,
    ∃ p r, c*(rho b p+1) ≤ r ∧ ∀ M : Finset Γ, (∀ a ∈ M, a ∈ band A L r) →
      ∃ E : Finset Γ, (∀ e ∈ E, e ∈ A) ∧
        ∀ (X : Type) [MulAction Γ X] (Y : Type) [Finite Y] (f : X → Y) (V : Finset Γ),
          ∃ q : X → Fin p, Reads Γ f q ∧ ∀ g ∈ M*S*M, Explains f E V q g

/-- A tractable normal subgroup. -/
def Tractable (A : Subgroup Γ) : Prop :=
  (∀ D : Subgroup Γ, D ≤ A → Group.FG D → ∃ k, K1 A D k) ∧ K2 A

/-- The proofs use (K1) in the form `Suffices`. -/
theorem k1_iff (A D : Subgroup Γ) (k : ℕ) : K1 A D k ↔ Suffices A D k := by
  constructor
  · intro h P S hP
    obtain ⟨L,L',hL,hL',h⟩ := h P S hP
    refine ⟨L,L',hL,hL',fun X _ Y _ f => ?_⟩
    obtain ⟨r,Z,r',rr,rZ,rr',m,m',a,b⟩ := h X Y f
    exact ⟨⟨fun j => ⟨Z j,r' j,rZ j,rr' j,m' j,fun x s hs => b j s hs x⟩,r,rr,m,
      fun x g hg n n' => a g hg x fun j => ⟨n j,n' j⟩⟩⟩
  · intro h P S hP
    obtain ⟨L,L',hL,hL',h⟩ := h P S hP
    refine ⟨L,L',hL,hL',fun X _ Y _ f => ?_⟩
    obtain ⟨a⟩ := h X Y f
    exact ⟨a.rep,fun j => (a.extra j).supp,fun j => (a.extra j).rep,a.rr,fun j => (a.extra j).sr,
      fun j => (a.extra j).rr,a.mem,fun j => (a.extra j).inList,
      fun g hg x n => a.agree x g hg (fun j => (n j).1) fun j => (n j).2,
      fun j s hs x => (a.extra j).same x s hs⟩

/-- The proofs use the statement with (5) in the form `Colors`. -/
theorem colors_iff (A : Subgroup Γ) (T : Finset Γ) (p : ℕ) : Colors A T p ↔
    ∃ E : Finset Γ, (∀ e ∈ E, e ∈ A) ∧
      ∀ (X : Type) [MulAction Γ X] (Y : Type) [Finite Y] (f : X → Y) (V : Finset Γ),
        ∃ q : X → Fin p, Reads Γ f q ∧ ∀ g ∈ T, Explains f E V q g := by
  refine exists_congr fun E => and_congr Iff.rfl ⟨fun h X _ Y _ f V => ?_,fun h X _ Y _ f V => ?_⟩
  · obtain ⟨q,hq,h⟩ := h X Y f V
    exact ⟨q,hq,fun g hg x e => h x g hg e.symm⟩
  · obtain ⟨q,hq,h⟩ := h X Y f V
    exact ⟨q,hq,fun x g hg e => h g hg x e.symm⟩

/-- The number `k(D)` is `Kernel.size A D`. It is the least number for which (K1) holds. -/
theorem size_least (A D : Subgroup Γ) (h : ∃ k, K1 A D k) :
    IsLeast {k | K1 A D k} (Kernel.size A D) := by
  have e : {k | K1 A D k} = {k | Suffices A D k} := Set.ext fun k => k1_iff A D k
  rw [e] at *
  obtain ⟨k,hk⟩ := h
  exact ⟨Nat.sInf_mem (s := {k | Suffices A D k}) ⟨k,(k1_iff A D k).mp hk⟩,
    fun _ hm => Kernel.size_le hm⟩

/-- The class `Kernel` of the proofs states the two properties. -/
theorem tractable_iff (A : Subgroup Γ) : Tractable A ↔ Kernel A := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun D hD fg => ?_,fun L S hS b' c => ?_⟩
    · obtain ⟨k,hk⟩ := a D hD fg
      exact ⟨k,(k1_iff A D k).mp hk⟩
    · obtain ⟨p,r,hr,h⟩ := b L S hS b' c
      exact ⟨p,r,by rwa [rho_eq],fun M hM => (colors_iff A _ p).mpr (h M hM)⟩
  · rintro ⟨a,b⟩
    refine ⟨fun D hD fg => ?_,fun L S hS b' c => ?_⟩
    · obtain ⟨k,hk⟩ := a D hD fg
      exact ⟨k,(k1_iff A D k).mpr hk⟩
    · obtain ⟨p,r,hr,h⟩ := b L S hS b' c
      exact ⟨p,r,by rwa [← rho_eq],fun M hM => (colors_iff A _ p).mp (h M hM)⟩

/-! ### Sections 4.3 to 4.5 -/

section Kernels
variable [Countable Γ]

/-- **Theorem 6** (RayjunWang, `Grid.grid`). -/
theorem theorem6 (A : Subgroup Γ) [A.Normal] (comm : ∀ a ∈ A, ∀ b ∈ A, a*b = b*a)
    (D : Subgroup Γ) (le : D ≤ A) (fg : Group.FG D) (d : ℕ) (rank : RationalRank D d) :
    (∃ k, K1 A D k) ∧ Kernel.size A D ≤ (d+1)*2^d := by
  have : IsMulCommutative A := IsMulCommutative.of_comm fun u v => Subtype.ext
    (comm u.val u.property v.val v.property)
  have cD : IsMulCommutative D := IsMulCommutative.of_comm fun u v => Subtype.ext
    (comm u.val (le u.property) v.val (le v.property))
  have h : Suffices A D ((abelianRank D+1)*2^abelianRank D) :=
    fun P S hP => SolvableHyperfinite.Grid.grid le fg P S hP
  have r : abelianRank D ≤ d := by
    refine rank_le D cD d fun x hx => ?_
    by_contra no
    push Not at no
    have := rank.2 ⟨fun j => ⟨x j,hx j⟩,fun m e => by
      by_contra ne
      refine no m ne (Subgroup.mem_bot.mpr ?_)
      exact (map_powers D.subtype (fun j => ⟨x j,hx j⟩) m).symm.trans (congrArg D.subtype e)⟩
    omega
  exact ⟨⟨_,(k1_iff A D _).mpr h⟩,(Kernel.size_le h).trans
    (Nat.mul_le_mul (Nat.succ_le_succ r) (Nat.pow_le_pow_right (by decide) r))⟩

/-- **Proposition 7.** -/
theorem proposition7 (A : Subgroup Γ) [A.Normal] (comm : ∀ a ∈ A, ∀ b ∈ A, a*b = b*a) :
    Tractable A := (tractable_iff A).mpr (kernel_abelian comm)

omit [Group Γ] [Countable Γ] in
/-- **Lemma 8.** -/
theorem lemma8 (D : Type) [Group D] [Finite D] (X : Type) [MulAction D X] (Y : Type) [Finite Y]
    (f : X → Y) : ∃ r : X → D, Reads D f r ∧
      ∀ x, ∀ g : D, f (r x • x) = f (r (g • x) • g • x) := by
  obtain ⟨r,a,-,b⟩ := finite_grid (⊤ : Subgroup D) (Set.toFinite _) X Y f
  exact ⟨r,a,fun x g => b x g (Subgroup.mem_top g)⟩

omit [Group Γ] [Countable Γ] in
/-- The number `F(b)`. -/
theorem F_eq (b : ℕ) : F b = 2^2^(100*b^2) := rfl

omit [Countable Γ] in
/-- **Lemma 9.** -/
theorem lemma9 (L : Subgroup Γ) [L.Normal] (fin : LocallyFiniteGroup L) (slow : SlowSeries L)
    (T : Finset Γ) (symm : ∀ t ∈ T, t⁻¹ ∈ T) (M : Finset Γ) (hM : ∀ a ∈ M, a ∈ L) :
    ∃ E : Finset Γ, (∀ e ∈ E, e ∈ L) ∧
      ∀ (X : Type) [MulAction Γ X] (Y : Type) [Finite Y] (f : X → Y) (V : Finset Γ),
        ∃ q : X → Fin (F (1+T.card)), Reads Γ f q ∧ ∀ g ∈ M*T*M, Explains f E V q g := by
  have h := ((mild_iff L).mpr ⟨fin,slow⟩).palette T symm M (by rwa [QuotientGroup.ker_mk'])
  rw [QuotientGroup.ker_mk',Nat.add_comm] at h
  exact (colors_iff L _ _).mp h

omit [Countable Γ] in
/-- **Proposition 10.** -/
theorem proposition10 (A : Subgroup Γ) [A.Normal] (fin : LocallyFiniteGroup A)
    (slow : SlowSeries A) : Tractable A :=
  (tractable_iff A).mpr (kernel_mild ((mild_iff A).mpr ⟨fin,slow⟩))

omit [Countable Γ] in
/-- **Lemma 11.** -/
theorem lemma11 (N N' : Subgroup Γ) [N.Normal] [N'.Normal] (le : N' ≤ N)
    (fc : FCGroup (Factor N' N)) : ∃ (N'' : Subgroup Γ) (_ : N''.Normal), N' ≤ N'' ∧ N'' ≤ N ∧
      (∀ a b : Factor N'' N, a*b = b*a) ∧ LocallyFiniteGroup (Factor N' N'') ∧
      FCGroup (Factor N' N'') ∧ SlowSeries (N''.map (QuotientGroup.mk' N')) := by
  have fc := (fc_iff N' N).mp fc
  have loc := cut_locFin fc
  have fc' := cut_fc le fc
  refine ⟨cut N' N,inferInstance,cut_ge,cut_le le,(comm_iff _ _).mpr fun a ha b hb =>
    cut_comm ha hb,(locFin_iff _ _).mpr loc,(fc_iff _ _).mpr fc',?_⟩
  exact ((mild_iff _).mp (mild_basic loc fc')).2

end Kernels

end PolycyclicQuotients.Printed
