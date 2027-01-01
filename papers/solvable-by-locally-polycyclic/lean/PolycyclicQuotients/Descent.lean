import PolycyclicQuotients.Cells
import PolycyclicQuotients.Kernels
import SolvableProof.Descent
import SolvableProof.Terminal

/-! # Descent along a chain

Proposition 28. The rounds of RayjunWang's proof (`Charts.descent`) follow its derived series. Here
they follow any finite chain of normal subgroups whose factors are tractable, and the number of
rounds is recorded, because the number of families of stage `i` is `2^(n+1)*c i`. -/

noncomputable section
namespace PolycyclicQuotients
open scoped Classical Pointwise commutatorElement
open SolvableHyperfinite (Sys Part Walk Trace BM)
open SolvableHyperfinite.Sys.Merge (Layer includeMoves)
open SolvableHyperfinite.Charts (Piece Valid Chart Ready marks Kernel)

/-! ### Charts along an isomorphism -/

section Isomorphisms
variable {Γ G : Type} [Group Γ] [Group G] {q : ℕ}

theorem reads_pull (ψ : G → Γ) {B : Type} {u : SolvableHyperfinite.Charts.Name G q → B}
    (h : SolvableHyperfinite.Reads G SolvableHyperfinite.Charts.Name.see u) :
    SolvableHyperfinite.Reads Γ SolvableHyperfinite.Charts.Name.see
      fun z : SolvableHyperfinite.Charts.Name Γ q => u ⟨fun g => z (ψ g)⟩ := by
  obtain ⟨V,hV⟩ := h
  refine ⟨V.image ψ,fun x y e => hV _ _ fun g hg => ?_⟩
  have := e (ψ g) (Finset.mem_image_of_mem ψ hg)
  rw [SolvableHyperfinite.Charts.Name.shift,SolvableHyperfinite.Charts.Name.shift] at this ⊢
  exact this

variable {X : Type} [MulAction Γ X] [MeasurableSpace X] [MeasurableConstSMul Γ X]
  [Countable Γ] [MeasurableEq X] {D : Sys Γ X}

omit [Countable Γ] [MeasurableEq X] in
/-- Charts for an isomorphic image of the group give charts for the group. -/
theorem ready_id {φ : Γ →* G} (bij : Function.Bijective φ) {I : Type} {Q : Sys.Merge.Job D I}
    (h : Ready φ Q) : Ready (MonoidHom.id Γ) Q := by
  let ψ : G ≃* Γ := (MulEquiv.ofBijective φ bij).symm
  have φψ (g : G) : φ (ψ g) = g := (MulEquiv.ofBijective φ bij).apply_symm_apply g
  have ψφ (g : Γ) : ψ (φ g) = g := (MulEquiv.ofBijective φ bij).symm_apply_apply g
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,fun P hP => ?_⟩
  obtain ⟨R,hR,⟨Z⟩⟩ := h (fun i => (P i).image φ) (fun i k hk => by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨g,hg,rfl⟩ := hP i a ha
    exact ⟨g,hg,rfl⟩)
  refine ⟨fun i => (R i).image ψ,?_,⟨⟨Z.T.image ψ,
    Finset.mem_image.mpr ⟨1,Z.one,map_one ψ⟩,?_,fun q hq => ?_⟩⟩⟩
  · intro i a ha b hb g hg
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    refine hR i v hv w hw g ?_
    rw [show g = (ψ w)⁻¹*ψ v from hg,map_mul,map_inv,φψ,φψ]
  · intro a ha
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨s⁻¹,Z.symm s hs,map_inv ψ s⟩
  have hq' : Z.T.card+1 ≤ q := by rwa [Finset.card_image_of_injective _ ψ.injective] at hq
  let b := Z.board q hq'
  let t (z : SolvableHyperfinite.Charts.Name Γ q) : SolvableHyperfinite.Charts.Name G q :=
    ⟨fun g => z (ψ g)⟩
  have ts (k : Γ) (z : SolvableHyperfinite.Charts.Name Γ q) : t (k • z) = φ k • t z := by
    apply SolvableHyperfinite.Charts.Name.ext
    intro g
    change z (ψ g*k) = z (ψ (g*φ k))
    rw [map_mul,ψφ]
  refine ⟨fun i j => ⟨fun z => (b.a i j).useAt (t z),fun z => ψ ((b.a i j).rep (t z)),
    reads_pull ψ (b.a i j).sr,(reads_pull ψ (b.a i j).rr).comp ψ⟩,fun z => b.cover (t z),
    fun i j z hz => Finset.mem_image_of_mem ψ (b.mem i j (t z) hz),?_⟩
  rintro i j _ ⟨x,hx,rfl⟩ z hz k dx dy hk
  rw [Subgroup.map_id] at hz
  have hz' : Valid ((D.K x).map φ) Z.T (t z) := by
    refine ⟨?_,?_⟩
    · rintro v w ⟨g,hg,m⟩
      refine hz.coset (v := ψ v) (w := ψ w) ?_
      rw [← map_inv,← map_mul,← m,ψφ]
      exact hg
    · intro s hs v m
      have := hz.detect (Finset.mem_image_of_mem ψ hs) (ψ v) (by rw [← map_mul]; exact m)
      refine ⟨_,this,?_⟩
      rw [map_mul,map_mul,map_inv,φψ,φψ]
  have dy' : (b.a i j).useAt (φ k • t z) := by rw [← ts]; exact dy
  have m := b.ok i j _ ⟨x,hx,rfl⟩ (t z) hz' (φ k) dx dy' (Finset.mem_image_of_mem φ hk)
  change z (ψ ((b.a i j).rep (t z))) = z (ψ ((b.a i j).rep (t (k • z)))*k)
  refine m.trans ?_
  change z (ψ ((b.a i j).rep (φ k • t z)*φ k)) = _
  rw [map_mul,ψφ,ts]

end Isomorphisms

/-! ### Rounds -/

section Rounds
variable {Γ X : Type} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
  [MeasurableConstSMul Γ X] [MeasurableEq X] {D : Sys Γ X} {H : D.Home} {V : X → Prop}

/-- One strategy with `n` rounds solves all jobs on `V` that have charts over the image of `π`.
This is `Charts.Strategy` of RayjunWang's proof with the number of rounds. -/
def Rounds (H : D.Home) (V : X → Prop) {J : Type} [Group J] (π : Γ →* J) (n : ℕ) : Prop :=
  ∃ ss : List (SolvableHyperfinite.Scale Γ), ss.length = n ∧
    ∀ {I : Type} [Finite I] (Q : Sys.Merge.Job D I), (∀ x, Q.dom x → V x) → Ready π Q →
      Sys.Merge.Plays H ss Q

theorem rounds_end (h : H.Heights V) {G : Type} [Group G] {φ : Γ →* G}
    (bij : Function.Bijective φ) : Rounds H V φ 0 := by
  refine ⟨[],rfl,fun Q hv hQ => SolvableHyperfinite.Charts.terminal (ready_id bij hQ) ?_⟩
  intro g m x
  obtain ⟨b,hb⟩ := h g m x
  exact ⟨b,fun y r hy => hb y r (hv y hy)⟩

theorem rounds_step {G J : Type} [Group G] [Group J] [Countable G] [Countable J] {φ : Γ →* G}
    {ρ : G →* J} (ker : Kernel ρ.ker) (sur : Function.Surjective ρ)
    (h : H.Lists V (ρ.comp φ)) {n : ℕ} (hn : Rounds H V φ n) :
    Rounds H V (ρ.comp φ) (n+1) := by
  obtain ⟨ss,rfl,hs⟩ := hn
  let L := MetabelianHyperfinite.ProperIntegerLength.ofCountable G
  refine ⟨SolvableHyperfinite.Charts.scale φ ρ.ker L :: ss,rfl,fun Q hv hQ => ?_⟩
  have h' : H.Lists Q.dom (ρ.comp φ) := by
    intro u m x
    obtain ⟨F,hF⟩ := h u m x
    exact ⟨F,fun y r hy => hF y r (hv y hy)⟩
  intro m B hB
  obtain ⟨t,ht⟩ := SolvableHyperfinite.Charts.descent hQ sur h' L m B hB
  refine ⟨t,fun u => ?_⟩
  obtain ⟨B',hB',d,hd⟩ := ht u
  exact ⟨B',hB',d,hs _ (fun x hx => hv x hx.1) hd⟩

/-- One round for each factor. -/
theorem rounds (S : ℕ → Subgroup Γ) [∀ i, (S i).Normal] (n : ℕ) (bot : S n = ⊥)
    (down : ∀ i, S (i+1) ≤ S i) (pas : ∀ i < n, Passes S n i)
    (heights : H.Heights V) (lists : ∀ i < n, H.Lists V (QuotientGroup.mk' (S i))) (m : ℕ) :
    ∀ i, i+m = n → Rounds H V (QuotientGroup.mk' (S i)) m := by
  induction m with
  | zero =>
    rintro i rfl
    refine rounds_end heights ⟨?_,QuotientGroup.mk'_surjective _⟩
    rw [← MonoidHom.ker_eq_bot_iff,QuotientGroup.ker_mk']
    exact bot
  | succ m ih =>
    intro i hi
    have hi' : i < n := by omega
    have : Countable (Γ ⧸ S i) := (QuotientGroup.mk'_surjective (S i)).countable
    rcases pas i hi' with h|⟨e,h⟩
    · let φ := QuotientGroup.mk' (S (i+1))
      let ρ : Γ ⧸ S (i+1) →* Γ ⧸ S i :=
        QuotientGroup.map (S (i+1)) (S i) (MonoidHom.id Γ) (down i)
      have eq : ρ.comp φ = QuotientGroup.mk' (S i) := MonoidHom.ext fun _ => rfl
      have sur : Function.Surjective ρ := by
        intro y
        obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (S i) y
        exact ⟨φ g,rfl⟩
      have : Countable (Γ ⧸ S (i+1)) := (QuotientGroup.mk'_surjective (S (i+1))).countable
      have ker : ρ.ker = (S i).map φ := by
        ext q
        obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (S (i+1)) q
        constructor
        · intro h
          exact ⟨g,(QuotientGroup.eq_one_iff g).mp h,rfl⟩
        · rintro ⟨a,ha,e⟩
          rw [← e]
          exact (QuotientGroup.eq_one_iff a).mpr ha
      rw [← eq]
      exact rounds_step (by rw [ker]; exact h) sur (by rw [eq]; exact lists i hi')
        (ih (i+1) (by omega))
    · -- the last factor is a subgroup of `Γ`
      obtain rfl : m = 0 := by omega
      exact rounds_step (φ := MonoidHom.id Γ) (by rw [QuotientGroup.ker_mk']; exact h)
        (QuotientGroup.mk'_surjective (S i)) (lists i hi')
        (rounds_end heights Function.bijective_id)

end Rounds

/-! ### Paths -/

section Paths
variable {Γ X : Type} [Group Γ] {P : Trace Γ X}

theorem walk_append {a b : ℕ} {x y z : X} {f g : Γ} (h : Walk P a x f y) (k : Walk P b y g z) :
    Walk P (a+b) x (g*f) z := by
  induction k with
  | nil => rwa [Nat.add_zero,one_mul]
  | more _ last ih =>
    rw [mul_assoc]
    exact .more (ih h) last

theorem walk_idle (idle : ∀ x, P x 1 x) (a : ℕ) (x : X) : Walk P a x 1 x := by
  induction a with
  | zero => exact .nil x
  | succ a ih =>
    have := Walk.more ih (idle x)
    rwa [mul_one] at this

end Paths

/-! ### The collections of all stages -/

variable {Γ X : Type} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
  [MeasurableConstSMul Γ X] [MeasurableEq X] {D : Sys Γ X}

/-- A mark of one of the collections before `i`. -/
def marked {k : ℕ → ℕ} (F : ∀ i, Layer D (k i)) (i : ℕ) : Trace Γ X :=
  fun x g y => ∃ j < i, (F j).cert x g y

/-- **Proposition 28.** Let the factors of the chain `S 0 ≥ S 1 ≥ ⋯ ≥ S n = 1` be tractable, and let
`c i` be a number of indices for charts in the subgroup `Q i` of `Γ/S 0` that serve the images of
the groups `D.K x` for `x ∈ V`. If (B1) and (B2) hold on `V`, then there are controlled marked
collections of `2^(n+1)*c i` families on `V`. They cover `V` up to a small set, their marks lie over
`Q i`, and the collection `i` is separated for all paths of `l i` steps that consist of short moves
and marks of earlier collections. -/
theorem descent (H : D.Home) {V : X → Prop} (hV : BM V) (n : ℕ) (S : ℕ → Subgroup Γ)
    [∀ i, (S i).Normal] (bot : S n = ⊥) (down : ∀ i, S (i+1) ≤ S i) (pas : ∀ i < n, Passes S n i)
    (heights : ∀ g m x, ∃ b, ∀ y, H.row m x y → V y → g ∈ D.K y → D.J b y g y)
    (lists : ∀ i < n, H.Lists V (QuotientGroup.mk' (S i)))
    {M : Set (Subgroup (Γ ⧸ S 0))} (hM : ∀ x, V x → (D.K x).map (QuotientGroup.mk' (S 0)) ∈ M)
    (Q : ℕ → Subgroup (Γ ⧸ S 0)) (c : ℕ → ℕ) (hc : ∀ i, Charts (Q i) (c i) M) (l : ℕ → ℕ)
    {k : ℕ → ℕ} (hk : ∀ i, k i = 2^(n+1)*c i) :
    ∃ F : ∀ i, Layer D (k i), (∀ i x, (F i).F.dom x → V x) ∧ (∀ i, H.Controls (F i).F.test) ∧
      D.Small (fun x => V x ∧ ∃ i, ¬ (F i).F.dom x) ∧
      (∀ i x g y, (F i).cert x g y → (g : Γ ⧸ S 0) ∈ Q i) ∧
      ∀ i j x (g : Γ) y, ((F i).F.atI j).dom x → ((F i).F.atI j).dom y → (g : Γ ⧸ S 0) ∈ Q i →
        Walk (includeMoves H (l i) (marked F i)) (l i) x g y → (F i).F.atI j x y := by
  have hh : H.Heights V := by
    intro g m x
    obtain ⟨b,hb⟩ := heights g m x
    exact ⟨12^b,fun y r v k => (hb y r v k).front⟩
  obtain ⟨ss,rfl,play⟩ := rounds S n bot down pas hh lists n 0 (Nat.zero_add n)
  obtain rfl : k = fun i => 2^ss.length*(2*c i) := funext fun i => by rw [hk,pow_succ,mul_assoc]
  let job (i : ℕ) : Sys.Merge.Job D Unit := {
    dom := V
    bm := hV
    count := fun _ => 2*c i
    area := fun _ => Part.full _
    allow := fun _ => {g | (g : Γ ⧸ S 0) ∈ Q i}
    keep := fun _ => {g | (g : Γ ⧸ S 0) ∈ Q i} }
  have ready (i : ℕ) : Ready (QuotientGroup.mk' (S 0)) (job i) := by
    have m : marks (QuotientGroup.mk' (S 0)) (job i) ⊆ M := by
      rintro _ ⟨x,hx,rfl⟩
      exact hM x hx
    refine ⟨fun _ => c i,fun _ => rfl,fun P hP => ?_⟩
    have sub : ∀ g ∈ P (), g ∈ Q i := by
      intro g hg
      obtain ⟨a,ha,rfl⟩ := hP () g hg
      exact ha
    obtain ⟨R,T,h⟩ := hc i (P ()) sub
    refine ⟨fun _ => R,fun _ v hv w hw g q => ?_,chart (h.sub m)⟩
    change (g : Γ ⧸ S 0) ∈ Q i
    rw [show (g : Γ ⧸ S 0) = w⁻¹*v from q]
    exact (Q i).mul_mem ((Q i).inv_mem (h.reps () w hw)) (h.reps () v hv)
  obtain ⟨A,hA⟩ := Sys.Merge.simultaneous H ss Unit ℕ SolvableHyperfinite.Serial.nat job l
    fun i => play (job i) (fun _ h => h) (ready i)
  refine ⟨fun i => (A i).layer (),fun i x h => (A i).here () h,fun i => (hA i).1 (),?_,
    fun i x g y h => (A i).keep () h,fun i j x g y dx dy hg w => ?_⟩
  · refine (Sys.Small.count fun i => (hA i).2.1).sub ?_
    rintro x ⟨v,i,no⟩
    exact ⟨i,v,fun ⟨_,h⟩ => no h⟩
  · refine (hA i).2.2 () j dx dy (w.map ?_) hg (w.inside (R := Part.full D.toAmbient) ?_)
    · rintro x g y (h|⟨j,hj,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j,hj,(),h⟩
    · rintro x g y (h|⟨j,_,h⟩)
      · exact h.1.front.ambient
      · exact (((A j).layer ()).goes h).ambient

end PolycyclicQuotients
