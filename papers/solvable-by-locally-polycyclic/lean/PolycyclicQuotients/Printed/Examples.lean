import PolycyclicQuotients.Example
import PolycyclicQuotients.Printed.Main

/-! # Section 2: groups outside the earlier results

The letters `x_1,x_2,…` are the numbers `0,1,…`, and words are lists of numbers. The ring `E` is the
ring `R` of the paper together with a unit, which is the empty word. -/

noncomputable section
namespace PolycyclicQuotients.Printed
open FiniteSeries Lamps Words Example
open scoped Classical

/-! ### Section 2.1 -/

/-- The definition of admissible words. -/
theorem admissible_iff (w : List ℕ) :
    Adm w ↔ ∀ n, ¬ ∃ u, u <:+: w ∧ u.length = 2^n ∧ ∀ a ∈ u, a < n := by
  constructor
  · rintro h n ⟨u,s,l,b⟩
    exact absurd (h n u s b) (by omega)
  · intro h n u s b
    by_contra l
    refine h n ⟨u.take (2^n),(List.take_prefix _ _).isInfix.trans s,?_,
      fun a ha => b a (List.mem_of_mem_take ha)⟩
    rw [List.length_take]
    omega

/-- The elements of `E` are the combinations of admissible words with coefficients in `O = ℤ[√2]`.
The product of two words is the longer word, or zero if that word is not admissible. -/
theorem word_ring : (∀ x y : E, (∀ w, Adm w → co x w = co y w) → x = y) ∧
    (∀ f : List ℕ →₀ O, ∃ x : E, ∀ w, Adm w → co x w = f w) ∧
    (∀ x y w, Adm w → co (x*y) w = ∑ p ∈ splits w, co x p.1 * co y p.2) ∧
    (∀ w (p : List ℕ × List ℕ), p ∈ splits w ↔ p.1 ++ p.2 = w) ∧
    (∀ v w, word v * word w = word (v ++ w)) ∧ (∀ w, ¬ Adm w → word w = 0) ∧ word [] = 1 := by
  refine ⟨fun x y => ext,exists_co,fun x y w => co_mul x y,fun w p => mem_splits,fun v w => ?_,
    fun w h => ext fun v hv => ?_,rfl⟩
  · rw [word,word,word,mono,mono,mono,← RingCon.coe_mul,MonoidAlgebra.single_mul_single,one_mul]
    rfl
  · rw [co_word w hv,co_zero]
    exact ite_eq_right fun e : w = v => (h (e ▸ hv)).elim

/-- The group `U` consists of all elements of `E` in which the empty word has the coefficient `1`,
that is, of all sums `1 + r` with `r ∈ R`. -/
theorem group_U (e : E) : (∃ u : U, ((u : Eˣ) : E) = e) ↔ co e [] = 1 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact cf_nil u
  · intro h
    obtain ⟨u,hu⟩ := exists_unit (x := e-1) (by rw [co_sub,h,co_one adm_nil]; simp)
    exact ⟨u,by rw [hu,add_sub_cancel]⟩

/-- The group `U_n` in the first `n` letters is nilpotent and polycyclic, and these groups exhaust
`U`. -/
theorem U_union : ∃ S : ℕ → Subgroup U, Monotone S ∧
    (∀ n, Group.IsNilpotent (S n) ∧ Polycyclic (S n)) ∧
    (∀ n u, u ∈ S n ↔ ∀ w, cf u w ≠ 0 → ∀ a ∈ w, a < n) ∧ ∀ u, ∃ n, u ∈ S n := by
  have mem (n : ℕ) (u : U) : u ∈ D n 1 ↔ ∀ w, cf u w ≠ 0 → ∀ a ∈ w, a < n :=
    ⟨fun h => h.1,fun h => ⟨h,fun w ne l => (ne (List.length_eq_zero_iff.mp (by omega))).elim⟩⟩
  refine ⟨fun n => D n 1,fun m n h u hu => (mem n u).mpr fun w k a ha =>
    ((mem m u).mp hu w k a ha).trans_le h,fun n => ⟨D_nilpotent n,D_polycyclic n 0⟩,mem,
    fun u => ?_⟩
  obtain ⟨n,hn⟩ := letters ((u : Eˣ) : E)
  exact ⟨n,(mem n u).mpr hn⟩

/-- The unit `ε = 1 + √2` and its inverse `√2 - 1`. -/
theorem epsilon : ((ε : Oˣ) : O) = 1 + Zsqrtd.sqrtd ∧ ((ε⁻¹ : Oˣ) : O) = Zsqrtd.sqrtd - 1 :=
  ⟨by decide,by decide⟩

/-- The group `V` is a semidirect product of `U` and `ℤ`. Conjugation by the generator `Words.turn`
of `ℤ`, which is `s` in the paper, multiplies the coefficient of every word with `l` letters by
`ε^l`. -/
theorem group_V (u : U) : ∃ u' : U,
    Words.turn * SemidirectProduct.inl u * Words.turn⁻¹ = (SemidirectProduct.inl u' : V) ∧
      ∀ w, cf u' w = ((ε : Oˣ) : O)^w.length * cf u w := by
  refine ⟨stretch ε u,?_,cf_stretch ε u⟩
  rw [conj_inl]
  have l : Words.turn.left = 1 := rfl
  have r : Words.turn.right.toAdd = 1 := rfl
  rw [l,r,one_mul,inv_one,mul_one,zpow_one]

/-- `V` is torsion-free and locally polycyclic, but it is not locally virtually nilpotent. -/
theorem V_properties : (∀ (v : V) (m : ℕ), 0 < m → v^m = 1 → v = 1) ∧
    (∀ H : Subgroup V, Group.FG H → Polycyclic H) ∧ ¬ LocalNil V :=
  ⟨fun _ _ => torsion_free_V,Words.local_V,V_not_nil⟩

/-- The definition of a locally virtually nilpotent group. -/
theorem local_nil_iff (Q : Type) [Group Q] : LocalNil Q ↔ ∀ H : Subgroup Q, Group.FG H →
    ∃ K : Subgroup H, Group.IsNilpotent K ∧ K.FiniteIndex := Iff.rfl

/-- **Lemma 3.** -/
theorem lemma3 (V' : Subgroup V) [V'.FiniteIndex] (B : Subgroup V') [B.Normal]
    (comm : ∀ a ∈ B, ∀ b ∈ B, a*b = b*a) : B = ⊥ := abelian_normal V' B comm

/-- The remark after Lemma 3. -/
theorem lemma3_solvable (V' : Subgroup V) [V'.FiniteIndex] (B : Subgroup V') [B.Normal]
    (h : Group.IsSolvable B) : B = ⊥ := Words.solvable_normal V' B h

/-! ### Section 2.2

The group `G` is the wreath product `ℤ ≀ V`, `right : G →* V` is its projection, and `right.ker` is
the subgroup `ℤ^(V)`. -/

/-- **Proposition 4**, 1. Theorem 1 applies to `G` with `N = ℤ^(V)`. -/
theorem proposition4_1 : Group.IsSolvable (right : G →* V).ker ∧
    LocalPoly (G ⧸ (right : G →* V).ker) ∧
    ∀ (X : Type) [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
      [MeasurableConstSMul G X], Hyperfinite G X :=
  have h := Example.local_V.ker (right : G →* V) onto
  ⟨ker_solvable,h,fun _ _ _ _ _ => theorem1 _ ker_solvable h.hirsch⟩

/-- **Proposition 4**, 2. -/
theorem proposition4_2 (g : G) (m : ℕ) (hm : 0 < m) (h : g^m = 1) : g = 1 := free_G g m hm h

/-- **Proposition 4**, 3. -/
theorem proposition4_3 (G' : Subgroup G) [G'.FiniteIndex] : ¬ Group.IsSolvable G' :=
  Example.not_solvable right onto G'

/-- **Proposition 4**, 4. The well-ordered type `ι` with a last element stands for the ordinals up
to `θ`, and `i ⋖ j` says that `j` is the successor of `i`. -/
theorem proposition4_4 (G' : Subgroup G) [G'.FiniteIndex] {ι : Type} [LinearOrder ι] [OrderBot ι]
    [OrderTop ι] [WellFoundedLT ι] (H : ι → Subgroup G') [∀ i, (H i).Normal] (bot : H ⊥ = ⊥)
    (top : H ⊤ = ⊤)
    (lim : ∀ i, ⊥ < i → (¬ ∃ j, j ⋖ i) → ∀ g, g ∈ H i ↔ ∃ j < i, g ∈ H j) :
    ∃ i j, i ⋖ j ∧ (¬ ∀ a b : Factor (H i) (H j), a*b = b*a) ∧
      ¬ ∀ a : Factor (H i) (H j), ∃ m, 0 < m ∧ a^m = 1 := chains right onto G' H bot top lim

/-- **Proposition 4**, 5. -/
theorem proposition4_5 : (∃ f : Wr Z Z →* G, Function.Injective f) ∧ ¬ LocalHirsch G :=
  ⟨embeds,G_not_local⟩

/-- **Proposition 4**, 6. -/
theorem proposition4_6 (M : Subgroup G) [M.Normal] (h : Group.IsSolvable M) :
    ¬ LocalNil (G ⧸ M) := G_quotient M h

/-- The only locally finite normal subgroup of `G` is the trivial one. -/
theorem G_locallyFinite (M : Subgroup G) (h : LocallyFiniteGroup M) : M = ⊥ := by
  refine eq_bot_iff.mpr fun u hu => ?_
  have : Finite (Subgroup.zpowers (⟨u,hu⟩ : M)) := h _ inferInstance
  obtain ⟨m,hm,k⟩ := isOfFinOrder_iff_pow_eq_one.mp (finite_zpowers.mp this)
  exact Subgroup.mem_bot.mpr (free_G u m hm (congrArg Subtype.val k))

/-- `G` is the union of an increasing sequence of solvable groups. -/
theorem G_union : ∃ S : ℕ → Subgroup G, Monotone S ∧ (∀ n, Group.IsSolvable (S n)) ∧
    ∀ g, ∃ n, g ∈ S n := by
  refine ⟨fun n => (W n).comap right,fun m n h => Subgroup.comap_mono fun v hv =>
    ⟨fun w k a ha => (hv.1 w k a ha).trans_le h,hv.2⟩,fun n => ?_,fun g => ?_⟩
  · have := (W_polycyclic n).solvable
    have := ker_solvable
    let f : (W n).comap (right : G →* V) →* W n := (right : G →* V).subgroupComap (W n)
    let i : (right : G →* V).ker →* (W n).comap (right : G →* V) :=
      Subgroup.inclusion fun g hg => by
        change right g ∈ W n
        rw [show right g = 1 from hg]
        exact one_mem _
    refine Group.isSolvable_of_ker_le_range i f fun g hg => ?_
    exact ⟨⟨g.val,congrArg Subtype.val (MonoidHom.mem_ker.mp hg)⟩,rfl⟩
  · obtain ⟨n,hn⟩ := letters (((right g).left : Eˣ) : E)
    exact ⟨n,hn,fun w ne l => (ne (List.length_eq_zero_iff.mp (by omega))).elim⟩

/-! ### Section 2.3

The group `Λ` is the wreath product `A₅ ≀ G`. Its subgroups `N 0 ≥ N 1 ≥ N 2` are `steps 0`,
`steps 1` and `steps 2`. The first is the kernel of the projection `down : Λ →* V`, the second is
`A₅^(G)`, and the third is trivial. -/

/-- **Proposition 5**, 1. The hypotheses of Theorem 2 hold for `Λ`. -/
theorem proposition5_1 : LocalPoly (Λ ⧸ steps 0) ∧
    (∀ a b : Factor (steps 1) (steps 0), a*b = b*a) ∧ FCGroup (steps 1) ∧
    ∀ (X : Type) [MulAction Λ X] [MeasurableSpace X] [StandardBorelSpace X]
      [MeasurableConstSMul Λ X], Hyperfinite Λ X := by
  have loc : LocalPoly (Λ ⧸ steps 0) := Example.local_V.ker down down_onto
  refine ⟨loc,steps_comm,lamps_fc,fun X _ _ _ _ => ?_⟩
  refine theorem2 2 steps steps_le rfl (condA_hirsch _ loc.hirsch) fun j hj => Or.inl ?_
  obtain rfl|rfl : j = 0 ∨ j = 1 := by omega
  · refine fun a => (Set.finite_singleton a).subset ?_
    rintro _ ⟨g,rfl⟩
    rw [Set.mem_singleton_iff,steps_comm g a,mul_inv_cancel_right]
  · exact fc_quotient lamps_fc _

/-- **Proposition 5**, 2. The group `Λ` maps onto `V`, and it has the properties 3 and 4 in
Proposition 4. -/
theorem proposition5_2 : Function.Surjective down ∧
    ∀ (Λ' : Subgroup Λ) [Λ'.FiniteIndex], ¬ Group.IsSolvable Λ' ∧
      ∀ {ι : Type} [LinearOrder ι] [OrderBot ι] [OrderTop ι] [WellFoundedLT ι]
        (H : ι → Subgroup Λ') [∀ i, (H i).Normal], H ⊥ = ⊥ → H ⊤ = ⊤ →
        (∀ i, ⊥ < i → (¬ ∃ j, j ⋖ i) → ∀ g, g ∈ H i ↔ ∃ j < i, g ∈ H j) →
        ∃ i j, i ⋖ j ∧ (¬ ∀ a b : Factor (H i) (H j), a*b = b*a) ∧
          ¬ ∀ a : Factor (H i) (H j), ∃ m, 0 < m ∧ a^m = 1 :=
  ⟨down_onto,fun V _ => ⟨Example.not_solvable down down_onto V,
    fun H _ bot top lim => chains down down_onto V H bot top lim⟩⟩

/-- **Proposition 5**, 3. -/
theorem proposition5_3 (M : Subgroup Λ) [M.Normal] (h : LocallyFiniteGroup M) :
    ¬ LocalHirsch (Λ ⧸ M) := lamps_quotient M h

/-- **Proposition 5**, 4. The second statement says that Theorem 1 does not apply to `Λ`. -/
theorem proposition5_4 : (∀ (M : Subgroup Λ) [M.Normal], Group.IsSolvable M → M = ⊥) ∧
    ∀ (M : Subgroup Λ) [M.Normal], Group.IsSolvable M → ¬ LocalHirsch (Λ ⧸ M) := by
  refine ⟨fun M _ => lamps_solvable M,fun M _ h => lamps_quotient M ?_⟩
  rw [lamps_solvable M h]
  exact fun B _ => Finite.of_injective (fun b : B => (b : (⊥ : Subgroup Λ))) Subtype.val_injective

/-- The group `S` at the end of Section 2.3 is `finitary`. It consists of all permutations of `ℕ`
that move only finitely many numbers. -/
theorem finitary_iff (σ : Equiv.Perm ℕ) : σ ∈ finitary ↔ {n | σ n ≠ n}.Finite := Iff.rfl

/-- The group `ℤ ≀ (S ≀ V)` at the end of Section 2.3. The group `S` is countable and locally
finite, and `S^(V)` is not an FC-group. The group `ℤ ≀ (S ≀ V)` maps onto `V` and contains `ℤ ≀ ℤ`,
and all its Borel actions are hyperfinite. -/
theorem middle_factor : Countable finitary ∧ LocallyFiniteGroup finitary ∧
    ¬ FCGroup (right : Wr finitary V →* V).ker ∧
    Function.Surjective ((right : Wr finitary V →* V).comp
      (right : Wr Z (Wr finitary V) →* Wr finitary V)) ∧
    (∃ f : Wr Z Z →* Wr Z (Wr finitary V), Function.Injective f) ∧
    ∀ (X : Type) [MulAction (Wr Z (Wr finitary V)) X] [MeasurableSpace X] [StandardBorelSpace X]
      [MeasurableConstSMul (Wr Z (Wr finitary V)) X], Hyperfinite (Wr Z (Wr finitary V)) X :=
  ⟨finitary_countable,finitary_local,finitary_lamps,onto.comp onto,middle_embeds,
    fun _ _ _ _ _ => corollary31 (.wreath _ _ (Or.inl (Group.isSolvable_of_comm mul_comm))
      (.wreath _ _ (Or.inr finitary_local)
        (iteratedWreath_base _ (condA_hirsch _ Example.local_V.hirsch))))⟩

end PolycyclicQuotients.Printed
