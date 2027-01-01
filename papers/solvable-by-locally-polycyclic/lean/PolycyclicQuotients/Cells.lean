import PolycyclicQuotients.Charts
import SolvableProof.FinalCell

/-! # From charts to cells

Proposition 21. The construction of RayjunWang's proof (`Charts.Scene`) is applied to a chart of
Section 3.2. All its finite sets lie in the subgroup of the chart. -/

noncomputable section
namespace PolycyclicQuotients
open scoped Classical Pointwise
open SolvableHyperfinite (Sys Part Batch BM)
open SolvableHyperfinite.Charts (Name Piece Valid Chart Scene symmList in_symmList inv_symmList)

/-! ### Charts of RayjunWang's proof -/

section Charts
variable {J : Type} [Group J] {I : Type} {H : Subgroup J} {c : I → ℕ} {P R : I → Finset J}
  {M : Set (Subgroup J)} {T : Finset J} {q : ℕ}

/-- The sets and representatives of a chart for names with `q` values. -/
theorem pieces (h : IsChart H c P R M T) (hq : T.card < q) :
    ∃ (a : ∀ i, Fin (c i) → Piece J q) (V : Finset J), (∀ g ∈ V, g ∈ H) ∧
      (∀ y z : Name J q, (∀ v ∈ V, y v = z v) → ∀ i j,
        (a i j).useAt y = (a i j).useAt z ∧ (a i j).rep y = (a i j).rep z) ∧
      (∀ z, ∃ i j, (a i j).useAt z) ∧ (∀ i j z, (a i j).useAt z → (a i j).rep z ∈ R i) ∧
      ∀ i j, ∀ K ∈ M, ∀ z, Valid K T z → ∀ g, (a i j).On (P i) z g := by
  obtain ⟨D,r,mem,⟨cov,V,hV,reads⟩,ok⟩ := h.rule q hq
  let rep (i : I) (j : Fin (c i)) (z : Name J q) : J := if z ∈ D i j then r i j z else 1
  have on {i : I} {j : Fin (c i)} {z : Name J q} (hz : z ∈ D i j) : rep i j z = r i j z :=
    ite_eq_left hz
  have same (y z : Name J q) (e : ∀ v ∈ V, y v = z v) (i : I) (j : Fin (c i)) :
      (y ∈ D i j) = (z ∈ D i j) ∧ rep i j y = rep i j z := by
    obtain ⟨a,b⟩ := reads y z e i j
    refine ⟨propext a,?_⟩
    by_cases hy : y ∈ D i j
    · rw [on hy,on (a.mp hy),b hy]
    · exact (ite_eq_right hy).trans (ite_eq_right fun k => hy (a.mpr k)).symm
  have see (y z : Name J q) (e : ∀ g ∈ V, Name.see (g • y) = Name.see (g • z)) :
      ∀ v ∈ V, y v = z v := fun v hv => by
    have := e v hv
    rwa [Name.shift,Name.shift] at this
  refine ⟨fun i j => {
    useAt := fun z => z ∈ D i j
    rep := rep i j
    sr := ⟨V,fun y z e => (same y z (see y z e) i j).1⟩
    rr := ⟨V,fun y z e => (same y z (see y z e) i j).2⟩ },V,hV,same,cov,fun i j z hz => ?_,
    fun i j K hK z hz g dx dy hg => ?_⟩
  · change rep i j z ∈ R i
    rw [on hz]
    exact mem i j z hz
  · change z (rep i j z) = z (rep i j (g • z) * g)
    rw [on dx,on dy]
    exact hz.coset (by simpa only [mul_assoc] using ok K hK z hz i g hg j dx dy)

/-- A chart of Section 3.2 as a chart of RayjunWang's proof. -/
theorem chart (h : IsChart H c P R M T) : Nonempty (Chart c P R M) := by
  refine ⟨⟨T,h.one,h.symm,fun q hq => ?_⟩⟩
  apply Classical.choice
  obtain ⟨a,V,-,-,cov,mem,ok⟩ := pieces h hq
  exact ⟨⟨a,cov,mem,ok⟩⟩

/-- A chart of RayjunWang's proof as a chart of Section 3.2. The tests are enlarged. Then equal
values at `r z` and `r (g • z) * g` mean equal cosets. -/
theorem typed [Countable J] [Finite I] (Z : Chart c P R M) : ∃ T, IsChart ⊤ c P R M T := by
  let _ := Fintype.ofFinite I
  let L := Finset.univ.biUnion R
  let V := Finset.univ.biUnion P
  let B := symmList (Z.T ∪ L*V*L⁻¹)
  have hB : Z.T ⊆ B := fun _ h => in_symmList (Finset.mem_union_left _ h)
  refine ⟨B,fun _ g _ => Subgroup.mem_top g,fun _ g _ => Subgroup.mem_top g,
    fun g _ => Subgroup.mem_top g,by simp [B,symmList],inv_symmList _,fun q hq => ?_⟩
  let b := Z.board q ((Finset.card_le_card hB).trans_lt hq)
  obtain ⟨W,hW⟩ := SolvableHyperfinite.reads_pi
    (u := fun (z : Name J q) (u : Σ i, Fin (c i)) => ((b.a u.1 u.2).useAt z,(b.a u.1 u.2).rep z))
    fun u => (b.a u.1 u.2).sr.pair (b.a u.1 u.2).rr
  refine ⟨fun i j => {z | (b.a i j).useAt z},fun i j => (b.a i j).rep,b.mem,
    ⟨b.cover,W,fun g _ => Subgroup.mem_top g,fun y z e i j => ?_⟩,fun K hK z hz i g hg j u v => ?_⟩
  · have e := hW y z fun g hg => by simpa only [Name.shift] using e g hg
    obtain ⟨a,b⟩ := Prod.mk.inj (congrFun e ⟨i,j⟩)
    exact ⟨iff_of_eq a,fun _ => b⟩
  · have e := b.ok i j K hK z ⟨hz.coset,fun _ hs => hz.detect (hB hs)⟩ g u v hg
    have t : (b.a i j).rep (g • z) * g * ((b.a i j).rep z)⁻¹ ∈ B :=
      in_symmList (Finset.mem_union_right _ (Finset.mul_mem_mul (Finset.mul_mem_mul
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,b.mem i j _ v⟩)
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩))
        (Finset.inv_mem_inv (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,b.mem i j _ u⟩))))
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using
      hz.detect t ((b.a i j).rep z) (by simpa only [mul_assoc,inv_mul_cancel,mul_one] using e)

/-- The construction of RayjunWang's proof, with all its finite sets in `H`. -/
theorem scene [Countable J] [Finite I] (h : IsChart H c P R M T) :
    ∃ Z : Scene c P R M, ∀ g ∈ Z.F, g ∈ H := by
  let _ := Fintype.ofFinite I
  let L := Finset.univ.biUnion R
  let V := Finset.univ.biUnion P
  have hL (i : I) : R i ⊆ L := fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  have hV (i : I) : P i ⊆ V := fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  let W := T ∪ L*V*L⁻¹
  let B := symmList W
  have hB : T ⊆ B := fun _ h => in_symmList (Finset.mem_union_left _ h)
  let _ : Fintype (B → SolvableHyperfinite.Clock.Color) := Fintype.ofFinite _
  let q := B.card+1+Fintype.card (B → SolvableHyperfinite.Clock.Color)
  let code : (B → SolvableHyperfinite.Clock.Color) ↪ Fin q :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (Nat.le_add_left _ _))
  have enough : B.card+1 ≤ q := Nat.le_add_right _ _
  obtain ⟨a,Y,hY,reads,cov,mem,ok⟩ := pieces (q := q) h ((Finset.card_le_card hB).trans_lt enough)
  let U := L ∪ Y
  let E := U ∪ U*V
  let C := E ∪ B*E
  let F := (V ∪ C) ∪ (B ∪ C⁻¹*C)
  -- finite subsets of `H`
  have un {A B : Finset J} (a : ∀ g ∈ A, g ∈ H) (b : ∀ g ∈ B, g ∈ H) : ∀ g ∈ A ∪ B, g ∈ H :=
    fun g hg => (Finset.mem_union.mp hg).elim (a g) (b g)
  have mu {A B : Finset J} (a : ∀ g ∈ A, g ∈ H) (b : ∀ g ∈ B, g ∈ H) : ∀ g ∈ A*B, g ∈ H := by
    intro g hg
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hg
    exact H.mul_mem (a x hx) (b y hy)
  have iv {A : Finset J} (a : ∀ g ∈ A, g ∈ H) : ∀ g ∈ A⁻¹, g ∈ H := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := Finset.mem_inv.mp hg
    exact H.inv_mem (a x hx)
  have lH : ∀ g ∈ L, g ∈ H := fun g hg => by
    obtain ⟨i,-,hg⟩ := Finset.mem_biUnion.mp hg
    exact h.reps i g hg
  have vH : ∀ g ∈ V, g ∈ H := fun g hg => by
    obtain ⟨i,-,hg⟩ := Finset.mem_biUnion.mp hg
    exact h.moves i g hg
  have wH : ∀ g ∈ W, g ∈ H := un h.tests (mu (mu lH vH) (iv lH))
  have bH : ∀ g ∈ B, g ∈ H := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact H.one_mem
    · exact un wH (iv wH) g hg
  have eH : ∀ g ∈ E, g ∈ H := un (un lH hY) (mu (un lH hY) vH)
  have cH : ∀ g ∈ C, g ∈ H := un eH (mu bH eH)
  refine ⟨{
    B := B
    one := by simp [B,symmList]
    symm := inv_symmList W
    ratios := fun i v hv w hw p hp => in_symmList (Finset.mem_union_right _
      (Finset.mul_mem_mul (Finset.mul_mem_mul (hL i hw) (hV i hp)) (Finset.inv_mem_inv (hL i hv))))
    q := q
    enough := enough
    code := code
    a := ⟨a,cov,mem,fun i j K hK z hz => ok i j K hK z ⟨hz.coset,fun _ hs => hz.detect (hB hs)⟩⟩
    U := U
    H := E
    C := C
    F := F
    mem := fun i => (hL i).trans Finset.subset_union_left
    query := fun i j y z e => reads y z (fun v hv => e v (Finset.mem_union_right _ hv)) i j
    sub := Finset.subset_union_left
    moves := fun i _ hv _ hp => Finset.mem_union_right _ (Finset.mul_mem_mul hv (hV i hp))
    sub' := Finset.subset_union_left
    near := Finset.subset_union_right
    shifts := fun i => (hV i).trans (Finset.subset_union_left.trans Finset.subset_union_left)
    centers := Finset.subset_union_right.trans Finset.subset_union_left
    colors := Finset.subset_union_left.trans Finset.subset_union_right
    words := fun _ hv _ hw => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mul_mem_mul (Finset.inv_mem_inv hv) hw)) },un (un vH cH) (un bH (mu (iv cH) cH))⟩

end Charts

/-! ### Cells -/

section Cells
variable {Γ X : Type} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X]
  [MeasurableConstSMul Γ X] [MeasurableEq X] (D : Sys Γ X)

/-- **Proposition 21.** For a chart with `c i` indices, moves `P i` and representatives `R i`
there is a finite set `F` in the subgroup of the chart. On a Borel set `Y` on which `K_x` belongs to
`M` and `F` returns with the bound `N` there are `2 * c i` families for the type `i`. They cover
`Y`, they are separated for the moves in `P i`, and points in one cell are compared with one bound
by an element of `(R i)⁻¹ * R i`. -/
theorem cells {I : Type} [Finite I] {H : Subgroup Γ} {c : I → ℕ} {P R : I → Finset Γ}
    {M : Set (Subgroup Γ)} {T : Finset Γ} (h : IsChart H c P R M T) :
    ∃ F : Finset Γ, (∀ g ∈ F, g ∈ H) ∧ ∀ (Y : X → Prop) (N : ℕ), BM Y →
      (∀ x, Y x → D.K x ∈ M ∧ ∀ g ∈ F, g ∈ D.K x → D.P N x (g • x)) →
      ∃ (W : ∀ i, Batch D.toAmbient (2*c i)) (N' : ℕ), (∀ i x, (W i).dom x → Y x) ∧
        (∀ x, Y x → ∃ i, (W i).dom x) ∧
        (∀ i j x y, ((W i).atI j).dom x → ((W i).atI j).dom y → D.link x y →
          (∃ g ∈ P i, D.P N y (g • x)) → (W i).atI j x y) ∧
        ∀ i j x y, (W i).atI j x y → ∃ g ∈ (R i)⁻¹ * R i, D.P N' y (g • x) := by
  obtain ⟨Z,hZ⟩ := scene h
  refine ⟨Z.F,hZ,fun Y N hY hN => ?_⟩
  obtain ⟨W⟩ := Sys.transfer D 0 N Z.F
  let Q : Sys.Merge.Job D I := {
    dom := Y
    bm := hY
    count := fun i => 2*c i
    area := fun _ => Part.full _
    allow := fun _ => Set.univ
    keep := fun _ => Set.univ }
  let ι (i : I) : Fin (2*c i) ≃ Bool × Fin (c i) := (Fintype.equivFinOfCardEq (by simp)).symm
  let k (i : I) (a : Bool × Fin (c i)) := Z.cell W a.1 i a.2 Q
  have dm (i : I) (a : Bool × Fin (c i)) (x : X) := Z.dom W a.1 i a.2 Q (x := x)
  refine ⟨fun i => ⟨fun j => k i (ι i j)⟩,Z.bound W,fun i x ⟨j,h⟩ => ((dm i _ x).mp h).1,
    fun x hx => ?_,?_,?_⟩
  · obtain ⟨i,j,hj⟩ := Z.a.cover (Z.name W (W.pick x) x)
    refine ⟨i,(ι i).symm (W.pick x,j),?_⟩
    change (k i (ι i ((ι i).symm (W.pick x,j)))).dom x
    rw [Equiv.apply_symm_apply]
    exact (dm i (W.pick x,j) x).mpr ⟨hx,W.covers (.refl D 0 x),hj⟩
  · rintro i j x y hx hy l ⟨g,hg,t⟩
    have hx := (dm i _ x).mp hx
    have hy := (dm i _ y).mp hy
    exact ⟨hx,hy,l,Z.separates W _ i _ hx.2.1 (fun f hf hk => ⟨D.refl,(hN x hx.1).2 f hf hk⟩)
      (hN x hx.1).1 ⟨l,t⟩ hg hx.2.2 hy.2.2⟩
  · exact fun i j x y t => ⟨_,Z.shift_mem W _ i _ t,(Z.move W _ i _ t).2⟩

/-- Proposition 21 for a chart with one type that serves all subgroups, with the costs `J`. -/
theorem cells_cost {H : Subgroup Γ} {k : ℕ} {P R T : Finset Γ}
    (h : IsChart H (fun _ : Unit => k) (fun _ => P) (fun _ => R) Set.univ T) :
    ∃ S : Finset Γ, (∀ g ∈ S, g ∈ H) ∧
      ∀ (Y : X → Prop) (m : ℕ), BM Y → (∀ x, Y x → ∀ g ∈ S, g ∈ D.K x → D.J m x g x) →
      ∃ (F : Batch D.toAmbient (2*k)) (b : ℕ), (∀ x, F.dom x → Y x) ∧ (∀ x, Y x → F.dom x) ∧
        F.Apart (fun x y => ∃ g ∈ P, D.J m x g y) ∧
        ∀ j x y, F.atI j x y → ∃ g ∈ H, D.J b x g y := by
  obtain ⟨S,hS,cell⟩ := cells D h
  refine ⟨S,hS,fun Y m hY hm => ?_⟩
  obtain ⟨W,N,sub,cov,sep,cost⟩ := cell Y (12^m) hY fun x hx => ⟨Set.mem_univ _,fun g hg hk =>
    (hm x hx g hg hk).front.2⟩
  obtain ⟨b,hb⟩ := D.moves_bounded (R⁻¹*R) N
  refine ⟨W (),b,sub (),fun x hx => ?_,fun j x y hx hy ⟨g,hg,t⟩ => ?_,fun j x y t => ?_⟩
  · obtain ⟨⟨⟩,hj⟩ := cov x hx
    exact hj
  · exact sep () j x y hx hy t.front.1 ⟨g,hg,t.front.2⟩
  · obtain ⟨g,hg,p⟩ := cost () j x y t
    refine ⟨g,?_,hb hg ⟨((W ()).atI j).ambient t,p⟩⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨u,hu',rfl⟩ := Finset.mem_inv.mp hu
    exact H.mul_mem (H.inv_mem (h.reps () u hu')) (h.reps () v hv)

end Cells

end PolycyclicQuotients
