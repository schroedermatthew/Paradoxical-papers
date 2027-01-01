import NilpotentQuotients.Merging
import NilpotentQuotients.Printed.Nilpotent

/-! # Section 8: descent and merging

The terms of Section 8.2 are the following structures of RayjunWang's proof. A marked collection of
`k` families is a term of `Layer D k`, with the families `F` and the marks `cert`. A task is a term
of `Job D I`, with the fields `dom`, `count`, `area`, `allow` and `keep` for `Y`, `k`, `Z`, `M` and
`L`. A solution of `τ` of multiplicity `b` is a term of `Answer τ b`. A bornology is a term of
`Scale Γ`, an `m`-tag is a term of `H.Tag m`, and `Plays H B τ` says that `τ` is playable for the
list `B` of bornologies. The theorems below unfold these definitions. -/

noncomputable section
namespace NilpotentQuotients.Printed
open MetabelianHyperfinite
open SolvableHyperfinite (Sys Scale Serial Walk Batch)
open SolvableHyperfinite.Charts (band Span Kernel)
open SolvableHyperfinite.Sys.Merge (Job Layer Answer Plays includeMoves)
open scoped Classical Pointwise

/-! ### Section 8.1 -/

section Passage
variable {Δ Q : Type} [Group Δ] [Group Q]

/-- The set `Σ_m` of all products `a*f` with `a ∈ A_m` and `|f| ≤ m`. -/
def SigmaM (A : Subgroup Δ) (L : ProperIntegerLength Δ) (m : ℕ) : Set Δ :=
  {g | ∃ a ∈ band A L m, ∃ f, L.len f ≤ m ∧ a*f = g}

/-- The inclusion `Σ_m Σ_m' ⊆ Σ_(m'+2m)`. -/
theorem sigma_mul (A : Subgroup Δ) [A.Normal] (L : ProperIntegerLength Δ) (m m' : ℕ) :
    SigmaM A L m * SigmaM A L m' ⊆ SigmaM A L (m'+2*m) := by
  rintro _ ⟨g,hg,h,hh,rfl⟩
  exact Span.mul hg hh

/-- A set that is bounded over `A`. -/
def BoundedOver (A : Subgroup Δ) (L : ProperIntegerLength Δ) (S : Set Δ) : Prop :=
  ∃ m, S ⊆ SigmaM A L m

/-- Finite sets are bounded over `A`, and so are subsets, unions and products of such sets. Their
images in `Q` are finite. -/
theorem bounded_over (π : Δ →* Q) (L : ProperIntegerLength Δ) :
    (∀ S : Set Δ, S.Finite → BoundedOver π.ker L S) ∧
    (∀ S S' : Set Δ, S ⊆ S' → BoundedOver π.ker L S' → BoundedOver π.ker L S) ∧
    (∀ S S' : Set Δ, BoundedOver π.ker L S → BoundedOver π.ker L S' →
      BoundedOver π.ker L (S ∪ S') ∧ BoundedOver π.ker L (S * S')) ∧
    ∀ S : Set Δ, BoundedOver π.ker L S → (π '' S).Finite := by
  let B := SolvableHyperfinite.Charts.scale (MonoidHom.id Δ) π.ker L
  exact ⟨fun _ h => B.finite h,fun _ _ h => B.sub h,fun _ _ h k => ⟨B.union h k,B.mul h k⟩,
    fun S h => SolvableHyperfinite.Charts.Span.finite_image (φ := MonoidHom.id Δ) h⟩

variable [Countable Δ] [Countable Q]

/-- **Lemma 23.** The new type is `none`, and the type `i` becomes `some i`. -/
theorem lemma23 (π : Δ →* Q) (sur : Function.Surjective π) (tract : Tractable π.ker)
    (L : ProperIntegerLength Δ) {I : Type} [Finite I] {c : I → ℕ} {P R : I → Finset Q}
    {M : Set (Subgroup Q)} {T : Finset Q} (chart : IsChart ⊤ c P R M T) :
    ∃ C : Finset Q, ∀ m : ℕ, ∃ d b : ℕ, ∀ P' : Option I → Finset Δ,
      (∀ i, ∀ g ∈ P' (some i), g ∈ SigmaM π.ker L m ∧ π g ∈ P i) →
      ∃ (R' : Option I → Finset Δ) (T' : Finset Δ),
        IsChart ⊤ (fun i : Option I => i.elim d c) P' R'
          {K | K.map π ∈ M ∧ ∀ v ∈ C, ∀ w ∈ C, v⁻¹*w ∈ K.map π →
            ∃ h ∈ K, π h = v⁻¹*w ∧ L.len h ≤ m} T' ∧
        ∀ i, (∀ g ∈ R' (some i), π g ∈ R i) ∧
          ∀ g ∈ (R' (some i))⁻¹ * R' (some i), g ∈ SigmaM π.ker L b := by
  have := (tractable_iff π.ker).mp tract
  obtain ⟨Z₀⟩ := NilpotentQuotients.chart chart
  obtain ⟨Z⟩ := SolvableHyperfinite.Charts.focus Z₀
  refine ⟨Z.C,fun m => ?_⟩
  obtain ⟨W⟩ := SolvableHyperfinite.Charts.layout sur L Z.B Z.C m
  refine ⟨Kernel.size π.ker W.D,W.m+2*(W.r+2*W.m),fun P' hP => ?_⟩
  obtain ⟨V,Y,hV,⟨N⟩⟩ := Z.combine (P' := P') W
    (M' := {K | K.map π ∈ M ∧ SolvableHyperfinite.Charts.Returns π L m Z.C K}) (fun _ h => h)
    fun i g hg => (hP i g hg).symm
  obtain ⟨T',hT⟩ := typed N
  refine ⟨Z.childReps W V Y,T',hT,fun i => ⟨fun g hg => ?_,fun g hg => ?_⟩⟩
  · change g ∈ V * (R i).image W.σ at hg
    obtain ⟨a,ha,s,hs,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
    have e : π a = 1 := SolvableHyperfinite.Charts.band_le (hV a ha)
    rw [map_mul,e,one_mul,W.σ.projects]
    exact hv
  · obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨u',hu',rfl⟩ := Finset.mem_inv.mp hu
    change u' ∈ V * (R i).image W.σ at hu'
    change v ∈ V * (R i).image W.σ at hv
    obtain ⟨a,ha,s,hs,rfl⟩ := Finset.mem_mul.mp hu'
    obtain ⟨a',ha',s',hs',rfl⟩ := Finset.mem_mul.mp hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨w',hw',rfl⟩ := Finset.mem_image.mp hs'
    exact (SolvableHyperfinite.Charts.cost_bound W (hV _ ha') (hV _ ha)
      (W.mem_U (Z.sub' (Z.sub (Z.mem i hw')))) (W.mem_U (Z.sub' (Z.sub (Z.mem i hw))))).1

end Passage

/-! ### Section 8.2 -/

section Tasks
variable {Γ X : Type} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
  [MeasurableConstSMul Γ X] [MeasurableEq X] {D : Sys Γ X} (H : D.Home) {I : Type}

omit [Countable Γ] [MeasurableEq X] in
/-- The definition of a marked collection with the families `F` and the marks `T`. -/
theorem marks_iff {k : ℕ} (F : Batch D.toAmbient k) (T : X → Γ → X → Prop) :
    (∃ S : Layer D k, S.F = F ∧ S.cert = T) ↔ (∀ x g y, T x g y → ∃ p, D.J p x g y) ∧
      ∀ x y, (∃ i, F.atI i x y) ↔ ∃ g, T x g y := by
  constructor
  · rintro ⟨S,rfl,rfl⟩
    exact ⟨fun _ _ _ h => (S.goes h).cost,
      fun _ _ => ⟨fun ⟨i,h⟩ => S.enough i h,fun ⟨_,h⟩ => S.occurs h⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨⟨F,T,fun x g y h => (b x y).mpr ⟨g,h⟩,fun i x y h => (b x y).mp ⟨i,h⟩,fun x g y h =>
      (a x g y h).elim fun _ k => k.goes⟩,rfl,rfl⟩

omit [Countable Γ] [MeasurableConstSMul Γ X] [MeasurableEq X] in
/-- The definition of a task. -/
theorem task_iff (Y : Set X) (k : I → ℕ) (Z : I → X → X → Prop) (M L : I → Set Γ) :
    (∃ τ : Job D I, {x | τ.dom x} = Y ∧ τ.count = k ∧ (∀ i x y, τ.area i x y ↔ Z i x y) ∧
      τ.allow = M ∧ τ.keep = L) ↔ MeasurableSet Y ∧ ∀ i, Equivalence (Z i) ∧
        MeasurableSet {z : X × X | Z i z.1 z.2} ∧ ∀ x y, Z i x y → D.link x y := by
  constructor
  · rintro ⟨τ,rfl,rfl,h,rfl,rfl⟩
    obtain rfl : Z = fun i x y => τ.area i x y := by
      funext i x y
      exact propext (h i x y).symm
    exact ⟨τ.bm,fun i => ⟨(τ.area i).equiv,(τ.area i).br,fun x y h => (τ.area i).ambient h⟩⟩
  · rintro ⟨hY,h⟩
    exact ⟨⟨(· ∈ Y),hY,k,fun i => ⟨Z i,(h i).2.1,fun x y => (h i).2.2 x y,(h i).1⟩,M,L⟩,rfl,rfl,
      fun _ _ _ => Iff.rfl,rfl,rfl⟩

omit [Countable Γ] [MeasurableConstSMul Γ X] [MeasurableEq X] in
/-- The definition of a solution of multiplicity `b`. For the type `i` it consists of a marked
collection of `b*k_i` families on `Y`, and `x Z_i y` and `g ∈ L_i` hold for the marks. -/
theorem solution_iff (τ : Job D I) (b : ℕ) (S : ∀ i, Layer D (b * τ.count i)) :
    (∃ A : Answer τ b, A.layer = S) ↔ ∀ i, (∀ j x, ((S i).F.atI j).dom x → τ.dom x) ∧
      ∀ x g y, (S i).cert x g y → τ.area i x y ∧ g ∈ τ.keep i := by
  constructor
  · rintro ⟨A,rfl⟩ i
    exact ⟨fun j _ h => A.here i ⟨j,h⟩,fun _ _ _ h => ⟨A.area i h,A.keep i h⟩⟩
  · intro h
    exact ⟨⟨S,fun i x ⟨j,k⟩ => (h i).1 j x k,fun i x g y k => ((h i).2 x g y k).1,
      fun i x g y k => ((h i).2 x g y k).2⟩,rfl⟩

variable {τ : Job D I} {b : ℕ} (S : Answer τ b)

/-- The solution covers. -/
def Covers : Prop :=
  SmallSet D {x | τ.dom x ∧ ∀ i j, ¬ ((S.layer i).F.atI j).dom x}

/-- The solution is controlled. -/
def Controlled : Prop := ∀ i x p, ∃ q, ∀ y z, H.ball p x y → (S.layer i).F.test y z → H.ball q x z

/-- The type `i` allows the triple `(x,g,y)`. -/
def Allows (τ : Job D I) (i : I) (x : X) (g : Γ) (y : X) : Prop := g ∈ τ.allow i ∧ τ.area i x y

/-- The solution separates the triple `(x,g,y)`. -/
def Separates (x : X) (g : Γ) (y : X) : Prop := ∀ i, Allows τ i x g y → ∀ j,
  ((S.layer i).F.atI j).dom x → ((S.layer i).F.atI j).dom y → (S.layer i).F.atI j x y

/-- The proofs use covering in the form `Answer.Covers`. -/
theorem covers_iff : S.Covers ↔ Covers S := by
  rw [Covers,small_iff]
  have e (x : X) : (τ.dom x ∧ ¬ S.covers x) ↔ τ.dom x ∧ ∀ i j, ¬ ((S.layer i).F.atI j).dom x := by
    refine and_congr Iff.rfl ⟨fun h i j k => h ⟨i,j,k⟩,?_⟩
    rintro h ⟨i,j,k⟩
    exact h i j k
  exact ⟨fun h => h.sub fun x => (e x).mpr,fun h => h.sub fun x => (e x).mp⟩

omit [Countable Γ] [MeasurableConstSMul Γ X] [MeasurableEq X] in
/-- The proofs use separation for sets of triples, in the form `Answer.Separates`. -/
theorem separates_iff (P : X → Γ → X → Prop) :
    S.Separates P ↔ ∀ x g y, P x g y → Separates S x g y :=
  ⟨fun h _ _ _ p i a j u v => h i j u v p a.1 a.2,
    fun h i j x g y u v p a b => h x g y p i ⟨a,b⟩ j u v⟩

omit [Countable Γ] [MeasurableConstSMul Γ X] [MeasurableEq X] in
/-- The task `τ[{x ∈ Y | t x = u},m,C,L]`. -/
theorem cut_task (τ : Job D I) (m : ℕ) (C L : Set Γ) (t : H.Tag m) (u : ℕ) :
    (∀ x, (τ.refine H m C L t u).dom x ↔ τ.dom x ∧ t x = u) ∧
    (τ.refine H m C L t u).count = τ.count ∧
    (∀ i x y, (τ.refine H m C L t u).area i x y ↔ τ.area i x y ∧ H.row m x y) ∧
    (∀ i, (τ.refine H m C L t u).allow i = τ.allow i ∩ C) ∧
    ∀ i, (τ.refine H m C L t u).keep i = τ.keep i ∩ L :=
  ⟨fun _ => Iff.rfl,rfl,fun _ _ _ => Iff.rfl,fun _ => rfl,fun _ => rfl⟩

omit [Countable Γ] [MeasurableConstSMul Γ X] in
/-- The task `τ + c`. The additional type is `none`. -/
theorem more_task (τ : Job D I) (c : ℕ) : (τ.add c).dom = τ.dom ∧
    ((τ.add c).count none = c ∧ (∀ x y, (τ.add c).area none x y ↔ D.link x y) ∧
      (τ.add c).allow none = Set.univ ∧ (τ.add c).keep none = Set.univ) ∧
    ∀ i, (τ.add c).count (some i) = τ.count i ∧ (τ.add c).area (some i) = τ.area i ∧
      (τ.add c).allow (some i) = τ.allow i ∧ (τ.add c).keep (some i) = τ.keep i :=
  ⟨rfl,⟨rfl,fun _ _ => Iff.rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

omit [Countable Γ] [MeasurableConstSMul Γ X] [MeasurableEq X] in
/-- The definition of an `m`-tag. -/
theorem tag_iff (m : ℕ) (t : X → ℕ) : (∃ T : H.Tag m, T.val = t) ↔ Measurable t ∧
    (∀ x y, H.row m x y → t x = t y) ∧ ∀ m' x, ∃ b, ∀ y, H.row m' x y → t y ≤ b := by
  constructor
  · rintro ⟨T,rfl⟩
    exact ⟨T.adm.bm,fun _ _ h => T.same h,T.adm.bounded⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨t,⟨a,c⟩,fun x y => b x y⟩,rfl⟩

/-- The maximum over the classes of `H_m` of a function that is bounded on all classes of the home
is an `m`-tag. -/
theorem maximum_tag (m : ℕ) (f : X → ℕ) (hf : Measurable f)
    (bd : ∀ m' x, ∃ b, ∀ y, H.row m' x y → f y ≤ b) :
    ∃ t : H.Tag m, ∀ x, IsGreatest {a | ∃ y, H.row m x y ∧ f y = a} (t x) := by
  let a : H.Adm f := ⟨hf,bd⟩
  refine ⟨a.tag m,fun x => ?_⟩
  have ne : {a | ∃ y, H.row m x y ∧ f y = a}.Nonempty := ⟨f x,x,(H.row m).refl x,rfl⟩
  have ba : BddAbove {a | ∃ y, H.row m x y ∧ f y = a} := by
    obtain ⟨b,hb⟩ := bd m x
    exact ⟨b,by rintro _ ⟨y,h,rfl⟩; exact hb y h⟩
  have up (y : X) (h : H.row m x y) : f y ≤ a.tag m x :=
    (a.above m y).trans_eq ((a.tag m).same h).symm
  have e : a.tag m x = sSup {a | ∃ y, H.row m x y ∧ f y = a} := by
    refine le_antisymm (SolvableHyperfinite.first_le fun y h => le_csSup ba ⟨y,h,rfl⟩)
      (csSup_le ne ?_)
    rintro _ ⟨y,h,rfl⟩
    exact up y h
  rw [e]
  exact ⟨Nat.sSup_mem ne ba,fun _ h => le_csSup ba h⟩

omit [Countable Γ] in
/-- The definition of a bornology. -/
theorem bornology_iff (P : Set Γ → Prop) : (∃ B : Scale Γ, B.ok = P) ↔ (∀ S, S.Finite → P S) ∧
    (∀ S S', P S → P S' → P (S ∪ S') ∧ P (S * S')) ∧ ∀ S S', S ⊆ S' → P S' → P S := by
  constructor
  · rintro ⟨B,rfl⟩
    exact ⟨fun _ h => B.finite h,fun _ _ h k => ⟨B.union h k,B.mul h k⟩,fun _ _ h => B.sub h⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨P,fun S => a S,fun S S' => c S S',fun S S' h k => (b S S' h k).1,
      fun S S' h k => (b S S' h k).2⟩,rfl⟩

/-- A task that is playable for the empty list of bornologies. -/
theorem playable_zero (τ : Job D I) : Plays H [] τ ↔
    ∀ (m N : ℕ) (C : Set Γ), C.Finite → ∃ t : H.Tag m, ∀ u : ℕ, ∃ L : Set Γ, L.Finite ∧ ∃ N' : ℕ,
      ∃ S : Answer (τ.refine H m C L t u) 1, Covers S ∧
        (∀ x g y, D.link x y → D.P N y (g • x) → Separates S x g y) ∧
        ∀ i x g y, (S.layer i).cert x g y → D.P N' y (g • x) := by
  constructor
  · intro h m N C hC
    obtain ⟨t,ht⟩ := h m C hC N
    refine ⟨t,fun u => ?_⟩
    obtain ⟨L,hL,S,⟨N',b⟩,c,s⟩ := ht u
    exact ⟨L,hL,N',S,(covers_iff S).mp c,
      fun x g y l p => (separates_iff S _).mp s x g y ⟨l,p⟩,fun i x g y k => (b ⟨i,k⟩).pass⟩
  · intro h m C hC N
    obtain ⟨t,ht⟩ := h m N C hC
    refine ⟨t,fun u => ?_⟩
    obtain ⟨L,hL,N',S,c,s,b⟩ := ht u
    refine ⟨L,hL,S,⟨N',?_⟩,(covers_iff S).mpr c,
      (separates_iff S _).mpr fun x g y k => s x g y k.ambient k.pass⟩
    rintro x g y ⟨i,k⟩
    exact ⟨(S.used ⟨i,k⟩).ambient,b i x g y k⟩

omit [Countable Γ] [MeasurableConstSMul Γ X] in
/-- A task that is playable for the bornologies `B 1, …, B r` with `r ≥ 1`. -/
theorem playable_succ (τ : Job D I) (B : Scale Γ) (Bs : List (Scale Γ)) : Plays H (B :: Bs) τ ↔
    ∀ (m : ℕ) (C : Set Γ), B.ok C → ∃ t : H.Tag m, ∀ u : ℕ, ∃ L : Set Γ, B.ok L ∧ ∃ c : ℕ,
      Plays H Bs ((τ.refine H m C L t u).add c) := Iff.rfl

end Tasks

/-! ### Section 8.3 -/

section Merge
variable {Γ X : Type} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
  [MeasurableConstSMul Γ X] [MeasurableEq X] {D : Sys Γ X} (H : D.Home)

/-- `Path H l marks a x g y` says that the triple `(x,g,y)` is joined by `a` steps. Each step has a
cost of at most `l` inside a class of `H_l`, or it belongs to `marks`. An `l`-path has `a = l`. -/
inductive Path (l : ℕ) (marks : X → Γ → X → Prop) : ℕ → X → Γ → X → Prop
  | nil (x : X) : Path l marks 0 x 1 x
  | short {a : ℕ} {x y z : X} {g f : Γ} (before : Path l marks a x g y) (cost : D.J l y f z)
      (row : H.row l y z) : Path l marks (a+1) x (f*g) z
  | mark {a : ℕ} {x y z : X} {g f : Γ} (before : Path l marks a x g y) (step : marks y f z) :
      Path l marks (a+1) x (f*g) z

omit [Countable Γ] [MeasurableConstSMul Γ X] [MeasurableEq X] in
/-- The proofs use paths in the form `Walk`. -/
theorem path_iff (l : ℕ) (marks : X → Γ → X → Prop) (a : ℕ) (x : X) (g : Γ) (y : X) :
    Path H l marks a x g y ↔ Walk (includeMoves H l marks) a x g y := by
  constructor
  · intro h
    induction h with
    | nil x => exact .nil x
    | short _ c r ih => exact .more ih (Or.inl ⟨c,r⟩)
    | mark _ s ih => exact .more ih (Or.inr s)
  · intro h
    induction h with
    | nil => exact .nil _
    | more _ s ih =>
      rcases s with ⟨c,r⟩|s
      · exact .short ih c r
      · exact .mark ih s

/-- The definition of an enumeration of `J` in which every element comes after finitely many others.
-/
theorem enumeration_iff {J : Type} (r : J → J → Prop) : (∃ s : Serial J, s.Before = r) ↔
    (∀ i, ¬ r i i) ∧ (∀ i j k, r i j → r j k → r i k) ∧ (∀ i j, r i j ∨ i = j ∨ r j i) ∧
      ∀ i, {j | r j i}.Finite := by
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨fun i => lt_irrefl (s.num i),fun _ _ _ => lt_trans,
      fun i j => (lt_trichotomy (s.num i) (s.num j)).imp_right (Or.imp_left fun h => s.inj h),
      fun i => (Set.finite_Iio (s.num i)).preimage s.inj.injOn⟩
  · rintro ⟨irr,tr,tri,fin⟩
    let num (i : J) : ℕ := {j | r j i}.ncard
    have up (j i : J) (h : r j i) : num j < num i :=
      Set.ncard_lt_ncard ⟨fun k hk => tr k j i hk h,fun s => irr j (s h)⟩ (fin i)
    have inj : Function.Injective num := fun i j e => by
      rcases tri i j with h|h|h
      · exact absurd e (up i j h).ne
      · exact h
      · exact absurd e (up j i h).ne'
    refine ⟨⟨num,inj⟩,?_⟩
    funext j i
    refine propext ⟨fun h => ?_,up j i⟩
    rcases tri j i with k|k|k
    · exact k
    · exact absurd h (by rw [k]; exact lt_irrefl _)
    · exact absurd h (up i j k).asymm

/-- The solutions `S i` are compatible for the numbers `l i`. The set `J` is enumerated by `s`, and
`s.Before j i` says that `j` comes before `i`. -/
def Compatible {I J : Type} (s : Serial J) {τ : J → Job D I} {b : ℕ} (l : J → ℕ)
    (S : ∀ i, Answer (τ i) b) : Prop :=
  ∀ i, Covers (S i) ∧ Controlled H (S i) ∧ ∀ x g y,
    Path H (l i) (fun x g y => ∃ j, s.Before j i ∧ ∃ a, ((S j).layer a).cert x g y) (l i) x g y →
      Separates (S i) x g y

/-- **Proposition 24.** -/
theorem proposition24 {I J : Type} [Finite I] (s : Serial J) (τ : J → Job D I)
    (B : List (Scale Γ)) (play : ∀ i, Plays H B (τ i)) (l : J → ℕ) :
    ∃ S : ∀ i, Answer (τ i) (2^B.length), Compatible H s l S := by
  obtain ⟨S,h⟩ := SolvableHyperfinite.Sys.Merge.simultaneous H B I J s τ l play
  refine ⟨S,fun i => ⟨(covers_iff _).mp (h i).2.1,fun a x p => ?_,fun x g y p => ?_⟩⟩
  · obtain ⟨q,hq⟩ := (h i).1 a x p
    exact ⟨q,fun _ _ => fun u v => hq u v⟩
  · refine (separates_iff _ _).mp (h i).2.2 x g y (((path_iff H _ _ _ _ _ _).mp p).map ?_)
    rintro x g y (a|⟨j,b,a⟩)
    · exact Or.inl a
    · exact Or.inr ⟨j,b,a⟩

end Merge

/-! ### Section 8.4 -/

section Descent
variable {Γ X : Type} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
  [MeasurableConstSMul Γ X] [MeasurableEq X] {D : Sys Γ X} (H : D.Home) (V : Set X)

/-- **(B1)** for the set `V` and the home `H`. -/
def B1 : Prop := ∀ (m : ℕ) (x : X) (g : Γ), ∃ b, ∀ y, H.row m x y → y ∈ V → g ∈ D.K y →
  D.J b y g y

/-- **(B2)** for the set `V`, the home `H` and the chain `N 0 ≥ N 1 ≥ ⋯ ≥ N n`. -/
def B2 (n : ℕ) (N : ℕ → Subgroup Γ) [∀ j, (N j).Normal] : Prop :=
  ∀ j < n, ∀ (m : ℕ) (x : X) (u : Γ ⧸ N j), ∃ F : Finset Γ, ∀ y, H.row m x y → y ∈ V →
    (∃ g ∈ D.K y, (g : Γ ⧸ N j) = u) → ∃ g ∈ F, g ∈ D.K y ∧ (g : Γ ⧸ N j) = u

variable (hV : MeasurableSet V) (n : ℕ) (N : ℕ → Subgroup Γ) [∀ j, (N j).Normal] (bot : N n = ⊥)
  (down : ∀ j, N (j+1) ≤ N j)
  (tract : ∀ j < n, Tractable ((N j).map (QuotientGroup.mk' (N (j+1))))) (b1 : B1 H V)
  (b2 : B2 H V n N)
include hV bot down tract b1 b2

/-- **Proposition 25.** The chain is continued by `N j = 1` for `j > n`. -/
theorem proposition25 (Q : ℕ → Subgroup (Γ ⧸ N 0)) (c : ℕ → ℕ)
    (chart : ∀ i, ∀ P : Finset (Γ ⧸ N 0), (∀ g ∈ P, g ∈ Q i) → ∃ R T : Finset (Γ ⧸ N 0),
      IsChart (Q i) (fun _ : Unit => c i) (fun _ => P) (fun _ => R) Set.univ T) (l : ℕ → ℕ) :
    ∃ F : ∀ i, Layer D (2^(n+1)*c i), (∀ i j x, ((F i).F.atI j).dom x → x ∈ V) ∧
      (∀ i, H.Controls (F i).F.test) ∧
      SmallSet D {x | x ∈ V ∧ ∃ i, ∀ j, ¬ ((F i).F.atI j).dom x} ∧
      (∀ i x g y, (F i).cert x g y → (g : Γ ⧸ N 0) ∈ Q i) ∧
      ∀ i j x (g : Γ) y, ((F i).F.atI j).dom x → ((F i).F.atI j).dom y → (g : Γ ⧸ N 0) ∈ Q i →
        Path H (l i) (fun x g y => ∃ j < i, (F j).cert x g y) (l i) x g y → (F i).F.atI j x y := by
  obtain ⟨F,a,b,c,d,e⟩ := descent H hV n N bot down
    (fun j hj => Or.inl ((tractable_iff _).mp (tract j hj))) (fun g m x => b1 m x g)
    (fun j hj u m x => b2 j hj m x u) Q c chart l (k := fun i => 2^(n+1)*c i) fun _ => rfl
  refine ⟨F,fun i j x h => a i x ⟨j,h⟩,b,(small_iff D _).mpr (c.sub ?_),d,
    fun i j x g y u v m p => e i j x g y u v m ((path_iff H _ _ _ _ _ _).mp p)⟩
  rintro x ⟨hx,i,h⟩
  exact ⟨hx,i,fun ⟨j,k⟩ => h j k⟩

/-- **Proposition 26.** -/
theorem proposition26 (inv : ∀ x y, D.E x y → x ∈ V → y ∈ V) (loc : LocalNil (Γ ⧸ N 0)) :
    SmallSet D V :=
  (small_iff D V).mpr (small H hV (fun _ _ e => inv _ _ e) n N bot down
    (fun j hj => Or.inl ((tractable_iff _).mp (tract j hj))) loc (fun g m x => b1 m x g)
    fun j hj u m x => b2 j hj m x u)

end Descent

end NilpotentQuotients.Printed
