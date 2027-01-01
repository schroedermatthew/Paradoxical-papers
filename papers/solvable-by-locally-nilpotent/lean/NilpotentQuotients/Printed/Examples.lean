import NilpotentQuotients.Example
import NilpotentQuotients.Printed.Main

/-! # Section 2: two groups outside the earlier results

The letters `x_1,x_2,…` are the numbers `0,1,…`, and words are lists of numbers. The ring `E` is the
ring `R` of the paper together with a unit, which is the empty word. -/

noncomputable section
namespace NilpotentQuotients.Printed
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

/-- The elements of `E` are the combinations of admissible words. The product of two words is the
longer word, or zero if that word is not admissible. -/
theorem word_ring : (∀ x y : E, (∀ w, Adm w → co x w = co y w) → x = y) ∧
    (∀ f : List ℕ →₀ ℤ, ∃ x : E, ∀ w, Adm w → co x w = f w) ∧
    (∀ v w, word v * word w = word (v ++ w)) ∧ (∀ w, ¬ Adm w → word w = 0) ∧ word [] = 1 := by
  refine ⟨fun x y => ext,fun f => ?_,fun v w => ?_,fun w h => ext fun v hv => ?_,rfl⟩
  · induction f using Finsupp.induction_linear with
    | zero => exact ⟨0,fun w _ => co_zero w⟩
    | add f g hf hg =>
      obtain ⟨x,hx⟩ := hf
      obtain ⟨y,hy⟩ := hg
      exact ⟨x+y,fun w h => by rw [co_add,hx w h,hy w h,add_apply]⟩
    | single v a =>
      refine ⟨a • word v,fun w h => ?_⟩
      rw [show co (a • word v) w = a • co (word v) w from map_zsmul (coh w) a _,co_word v h,
        Finsupp.single_apply]
      by_cases e : v = w
      · simp [e]
      · simp [e,Ne.symm e]
  · rw [word,word,word,← RingCon.coe_mul,MonoidAlgebra.single_mul_single,one_mul]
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

/-- The group `U_n` in the first `n` letters is nilpotent, and these groups exhaust `U`. -/
theorem U_union : ∃ S : ℕ → Subgroup U, Monotone S ∧ (∀ n, Group.IsNilpotent (S n)) ∧
    (∀ n u, u ∈ S n ↔ ∀ w, cf u w ≠ 0 → ∀ a ∈ w, a < n) ∧ ∀ u, ∃ n, u ∈ S n := by
  have mem (n : ℕ) (u : U) : u ∈ D n 1 ↔ ∀ w, cf u w ≠ 0 → ∀ a ∈ w, a < n :=
    ⟨fun h => h.1,fun h => ⟨h,fun w ne l => (ne (List.length_eq_zero_iff.mp (by omega))).elim⟩⟩
  refine ⟨fun n => D n 1,fun m n h u hu => (mem n u).mpr fun w k a ha =>
    ((mem m u).mp hu w k a ha).trans_le h,D_nilpotent,mem,fun u => ?_⟩
  obtain ⟨n,hn⟩ := letters ((u : Eˣ) : E)
  exact ⟨n,(mem n u).mpr hn⟩

/-- `U` is locally nilpotent and torsion-free. -/
theorem U_properties : (∀ H : Subgroup U, Group.FG H → Group.IsNilpotent H) ∧
    ∀ (u : U) (m : ℕ), 0 < m → u^m = 1 → u = 1 :=
  ⟨fun H _ => locally_nilpotent H,fun _ _ => Words.torsion_free⟩

/-- **Lemma 3.** -/
theorem lemma3 (V : Subgroup U) [V.FiniteIndex] (B : Subgroup V) [B.Normal]
    (comm : ∀ a ∈ B, ∀ b ∈ B, a*b = b*a) : B = ⊥ := abelian_normal V B comm

/-- The remark after Lemma 3. -/
theorem lemma3_solvable (V : Subgroup U) [V.FiniteIndex] (B : Subgroup V) [B.Normal]
    (h : Group.IsSolvable B) : B = ⊥ := Words.solvable_normal V B h

/-! ### Section 2.2

The group `G` is the wreath product `ℤ ≀ U`, `right : G →* U` is its projection, and `right.ker` is
the subgroup `ℤ^(U)`. -/

/-- **Proposition 4**, 1. Theorem 1 applies to `G` with `N = ℤ^(U)`. -/
theorem proposition4_1 : Group.IsSolvable (right : G →* U).ker ∧
    LocalNil (G ⧸ (right : G →* U).ker) ∧
    ∀ (X : Type) [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
      [MeasurableConstSMul G X], Hyperfinite G X :=
  have h := local_ker (right : G →* U) onto local_U
  ⟨ker_solvable,h,fun _ _ _ _ _ => theorem1 _ ker_solvable h⟩

/-- **Proposition 4**, 2. -/
theorem proposition4_2 (g : G) (m : ℕ) (hm : 0 < m) (h : g^m = 1) : g = 1 := free_G g m hm h

/-- **Proposition 4**, 3. -/
theorem proposition4_3 (V : Subgroup G) [V.FiniteIndex] : ¬ Group.IsSolvable V :=
  Example.not_solvable right onto V

/-- **Proposition 4**, 4. The well-ordered type `ι` with a last element stands for the ordinals up
to `θ`, and `i ⋖ j` says that `j` is the successor of `i`. -/
theorem proposition4_4 (V : Subgroup G) [V.FiniteIndex] {ι : Type} [LinearOrder ι] [OrderBot ι]
    [OrderTop ι] [WellFoundedLT ι] (H : ι → Subgroup V) [∀ i, (H i).Normal] (bot : H ⊥ = ⊥)
    (top : H ⊤ = ⊤)
    (lim : ∀ i, ⊥ < i → (¬ ∃ j, j ⋖ i) → ∀ g, g ∈ H i ↔ ∃ j < i, g ∈ H j) :
    ∃ i j, i ⋖ j ∧ (¬ ∀ a b : Factor (H i) (H j), a*b = b*a) ∧
      ¬ ∀ a : Factor (H i) (H j), ∃ m, 0 < m ∧ a^m = 1 := chains right onto V H bot top lim

/-- **Proposition 4**, 5. -/
theorem proposition4_5 : (∃ f : Wr Z Z →* G, Function.Injective f) ∧ ¬ LocalNil G :=
  ⟨embeds,G_not_local⟩

/-- **Proposition 4**, 6. -/
theorem proposition4_6 (M : Subgroup G) [M.Normal] (h : Group.IsSolvable M) :
    ¬ LocallyFiniteGroup (G ⧸ M) := G_quotient M h

/-- The only locally finite normal subgroup of `G` is the trivial one. -/
theorem G_locallyFinite (M : Subgroup G) (h : LocallyFiniteGroup M) : M = ⊥ := by
  refine eq_bot_iff.mpr fun u hu => ?_
  have : Finite (Subgroup.zpowers (⟨u,hu⟩ : M)) := h _ inferInstance
  obtain ⟨m,hm,k⟩ := isOfFinOrder_iff_pow_eq_one.mp (finite_zpowers.mp this)
  exact Subgroup.mem_bot.mpr (free_G u m hm (congrArg Subtype.val k))

/-- `G` is the union of an increasing sequence of solvable groups. -/
theorem G_union : ∃ S : ℕ → Subgroup G, Monotone S ∧ (∀ n, Group.IsSolvable (S n)) ∧
    ∀ g, ∃ n, g ∈ S n := by
  obtain ⟨S,mono,nil,-,all⟩ := U_union
  refine ⟨fun n => (S n).comap right,fun m n h => Subgroup.comap_mono (mono h),fun n => ?_,
    fun g => all (right g)⟩
  have := nil n
  have := ker_solvable
  let f : (S n).comap (right : G →* U) →* S n := (right : G →* U).subgroupComap (S n)
  let i : (right : G →* U).ker →* (S n).comap (right : G →* U) :=
    Subgroup.inclusion fun g hg => by
      change right g ∈ S n
      rw [show right g = 1 from hg]
      exact one_mem _
  refine Group.isSolvable_of_ker_le_range i f fun g hg => ?_
  exact ⟨⟨g.val,congrArg Subtype.val (MonoidHom.mem_ker.mp hg)⟩,rfl⟩

/-! ### Section 2.3

The group `Λ` is the wreath product `A₅ ≀ G`. Its subgroups `N 0 ≥ N 1 ≥ N 2` are `steps 0`,
`steps 1` and `steps 2`. The first is the kernel of the projection `down : Λ →* U`, the second is
`A₅^(G)`, and the third is trivial. -/

/-- **Proposition 5**, 1. The hypotheses of Theorem 2 hold for `Λ`. -/
theorem proposition5_1 : LocalNil (Λ ⧸ steps 0) ∧
    (∀ a b : Factor (steps 1) (steps 0), a*b = b*a) ∧ FCGroup (steps 1) ∧
    ∀ (X : Type) [MulAction Λ X] [MeasurableSpace X] [StandardBorelSpace X]
      [MeasurableConstSMul Λ X], Hyperfinite Λ X := by
  have loc : LocalNil (Λ ⧸ steps 0) := local_ker down down_onto local_U
  refine ⟨loc,steps_comm,lamps_fc,fun X _ _ _ _ => ?_⟩
  refine theorem2 2 steps steps_le rfl loc (fun j hj => ?_) fun _ => Or.inl lamps_fc
  obtain rfl : j = 0 := by omega
  refine fun a => (Set.finite_singleton a).subset ?_
  rintro _ ⟨g,rfl⟩
  rw [Set.mem_singleton_iff,steps_comm g a,mul_inv_cancel_right]

/-- **Proposition 5**, 2. The group `Λ` maps onto `U`, and it has the properties 3 and 4 in
Proposition 4. -/
theorem proposition5_2 : Function.Surjective down ∧
    ∀ (V : Subgroup Λ) [V.FiniteIndex], ¬ Group.IsSolvable V ∧
      ∀ {ι : Type} [LinearOrder ι] [OrderBot ι] [OrderTop ι] [WellFoundedLT ι]
        (H : ι → Subgroup V) [∀ i, (H i).Normal], H ⊥ = ⊥ → H ⊤ = ⊤ →
        (∀ i, ⊥ < i → (¬ ∃ j, j ⋖ i) → ∀ g, g ∈ H i ↔ ∃ j < i, g ∈ H j) →
        ∃ i j, i ⋖ j ∧ (¬ ∀ a b : Factor (H i) (H j), a*b = b*a) ∧
          ¬ ∀ a : Factor (H i) (H j), ∃ m, 0 < m ∧ a^m = 1 :=
  ⟨down_onto,fun V _ => ⟨Example.not_solvable down down_onto V,
    fun H _ bot top lim => chains down down_onto V H bot top lim⟩⟩

/-- **Proposition 5**, 3. -/
theorem proposition5_3 (M : Subgroup Λ) [M.Normal] (h : LocallyFiniteGroup M) :
    ¬ LocalNil (Λ ⧸ M) := lamps_quotient M h

/-- **Proposition 5**, 4. The second statement says that Theorem 1 does not apply to `Λ`. -/
theorem proposition5_4 : (∀ (M : Subgroup Λ) [M.Normal], Group.IsSolvable M → M = ⊥) ∧
    ∀ (M : Subgroup Λ) [M.Normal], Group.IsSolvable M → ¬ LocalNil (Λ ⧸ M) := by
  refine ⟨fun M _ => lamps_solvable M,fun M _ h => lamps_quotient M ?_⟩
  rw [lamps_solvable M h]
  exact fun B _ => Finite.of_injective (fun b : B => (b : (⊥ : Subgroup Λ))) Subtype.val_injective

end NilpotentQuotients.Printed
