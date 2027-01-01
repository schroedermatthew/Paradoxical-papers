import NilpotentQuotients.Chains
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing

/-! # A locally nilpotent group without abelian normal subgroups

Letters are natural numbers. A word is admissible if no block of `2^n` consecutive letters
uses only the first `n` letters. The integer combinations of admissible words form a ring `E`,
in which a product of words is zero if it is not admissible. The group `U` consists of the
elements with constant term one. -/

noncomputable section
namespace NilpotentQuotients.Words
open scoped Classical commutatorElement

/-! ### Admissible words -/

/-- Every block with letters among the first `n` is shorter than `2^n`. -/
def Adm (w : List ℕ) : Prop := ∀ n, ∀ u, u <:+: w → (∀ a ∈ u, a < n) → u.length < 2^n

theorem Adm.sub {u w : List ℕ} (h : Adm w) (s : u <:+: w) : Adm u :=
  fun n v hv => h n v (hv.trans s)

theorem adm_nil : Adm [] := by
  intro n u hu _
  rw [List.eq_nil_of_infix_nil hu]
  simp

theorem prefix_mid {n : ℕ} {t u v : List ℕ} (h : n ∉ t) (s : t <+: u ++ n :: v) : t <+: u := by
  rcases List.prefix_or_prefix_of_prefix s (List.prefix_append u (n :: v)) with k|⟨r,rfl⟩
  · exact k
  · cases r with
    | nil => simp
    | cons a r =>
      have := (List.prefix_append_right_inj u).mp s
      obtain ⟨rfl,-⟩ := List.cons_prefix_cons.mp this
      simp at h

/-- A block of `u x v` that avoids `x` lies in `u` or in `v`. -/
theorem infix_mid {n : ℕ} {t v : List ℕ} (h : n ∉ t) (u : List ℕ) (s : t <:+: u ++ n :: v) :
    t <:+: u ∨ t <:+: v := by
  induction u with
  | nil =>
    rcases List.infix_cons_iff.mp s with p|p
    · exact Or.inl (prefix_mid (u := []) h p).isInfix
    · exact Or.inr p
  | cons a u ih =>
    rcases List.infix_cons_iff.mp s with p|p
    · exact Or.inl (prefix_mid (u := a :: u) h p).isInfix
    · exact (ih p).imp (fun k => k.trans (List.suffix_cons a u).isInfix) id

/-- If `u` and `v` are admissible words in the first `n` letters, then `u x v` is admissible
for the next letter `x`. -/
theorem adm_mid {n : ℕ} {u v : List ℕ} (hu : Adm u) (hv : Adm v) (lu : ∀ a ∈ u, a < n)
    (lv : ∀ a ∈ v, a < n) : Adm (u ++ n :: v) := by
  intro m t ht hl
  by_cases hm : m ≤ n
  · have no : n ∉ t := fun h => absurd (hl n h) (by omega)
    rcases infix_mid no u ht with s|s
    · exact hu m t s hl
    · exact hv m t s hl
  · have a := hu n u (List.infix_refl u) lu
    have b := hv n v (List.infix_refl v) lv
    have c := ht.length_le
    rw [List.length_append,List.length_cons] at c
    have d : 2^(n+1) ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at d
    omega

/-! ### The ring -/

abbrev A := MonoidAlgebra ℤ (FreeMonoid ℕ)

/-- The ways to cut a word in two. -/
def splits (w : List ℕ) : Finset (List ℕ × List ℕ) :=
  (Finset.range (w.length+1)).image fun i => (w.take i,w.drop i)

theorem mem_splits {w : List ℕ} {p : List ℕ × List ℕ} : p ∈ splits w ↔ p.1 ++ p.2 = w := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact List.take_append_drop i w
  · rintro rfl
    exact Finset.mem_image.mpr ⟨p.1.length,by simp,by simp⟩

/-- The coefficient of a word in a combination of words. -/
def rd (a : A) (w : List ℕ) : ℤ := a.coeff (FreeMonoid.ofList w)

theorem rd_mul (a b : A) (w : List ℕ) : rd (a*b) w = ∑ p ∈ splits w, rd a p.1 * rd b p.2 := by
  let ι : List ℕ × List ℕ ↪ FreeMonoid ℕ × FreeMonoid ℕ :=
    ⟨fun p => (FreeMonoid.ofList p.1,FreeMonoid.ofList p.2),fun p q h =>
      Prod.ext (FreeMonoid.ofList.inj (Prod.mk.inj h).1)
        (FreeMonoid.ofList.inj (Prod.mk.inj h).2)⟩
  rw [rd,MonoidAlgebra.coeff_mul_antidiag a b (FreeMonoid.ofList w) ((splits w).map ι) ?_,
    Finset.sum_map]
  · rfl
  · rintro ⟨u,v⟩
    constructor
    · intro h
      obtain ⟨p,hp,e⟩ := Finset.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [← FreeMonoid.ofList_append]
      exact congrArg FreeMonoid.ofList (mem_splits.mp hp)
    · intro h
      refine Finset.mem_map.mpr ⟨(FreeMonoid.toList u,FreeMonoid.toList v),?_,rfl⟩
      rw [mem_splits]
      have := congrArg FreeMonoid.toList h
      simpa using this

/-- Two combinations of words are identified if they agree on the admissible words. -/
def con : RingCon A where
  r a b := ∀ w : List ℕ, Adm w → rd a w = rd b w
  iseqv := ⟨fun _ _ _ => rfl,fun h w k => (h w k).symm,fun h k w l => (h w l).trans (k w l)⟩
  add' h k w l := congrArg₂ (· + ·) (h w l) (k w l)
  mul' h k w l := by
    rw [rd_mul,rd_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have e := mem_splits.mp hp
    rw [h p.1 (l.sub (e ▸ (List.prefix_append p.1 p.2).isInfix)),
      k p.2 (l.sub (e ▸ (List.suffix_append p.1 p.2).isInfix))]

abbrev E := con.Quotient

/-- The coefficient of a word. It is zero if the word is not admissible. -/
def co (e : E) (w : List ℕ) : ℤ :=
  if h : Adm w then Quotient.liftOn' e (fun a : A => rd a w) (fun _ _ r => r w h) else 0

theorem co_mk (a : A) {w : List ℕ} (h : Adm w) : co (a : E) w = rd a w := by
  rw [co,dite_eq_left h]
  rfl

theorem co_not (e : E) {w : List ℕ} (h : ¬ Adm w) : co e w = 0 := by
  rw [co,dite_eq_right h]

theorem ext {x y : E} (h : ∀ w, Adm w → co x w = co y w) : x = y := by
  obtain ⟨a,rfl⟩ := con.mk'_surjective x
  obtain ⟨b,rfl⟩ := con.mk'_surjective y
  refine con.eq.mpr fun w hw => ?_
  have := h w hw
  rwa [show con.mk' a = (a : E) from rfl,show con.mk' b = (b : E) from rfl,co_mk a hw,
    co_mk b hw] at this

theorem co_add (x y : E) (w : List ℕ) : co (x+y) w = co x w + co y w := by
  by_cases h : Adm w
  · obtain ⟨a,rfl⟩ := con.mk'_surjective x
    obtain ⟨b,rfl⟩ := con.mk'_surjective y
    rw [← map_add]
    change co ((a+b : A) : E) w = co (a : E) w + co (b : E) w
    rw [co_mk _ h,co_mk _ h,co_mk _ h]
    rfl
  · simp [co_not _ h]

/-- The coefficients of `x`, as an additive map. -/
def coh (w : List ℕ) : E →+ ℤ := AddMonoidHom.mk' (fun x => co x w) fun x y => co_add x y w

theorem co_zero (w : List ℕ) : co 0 w = 0 := map_zero (coh w)
theorem co_sub (x y : E) (w : List ℕ) : co (x-y) w = co x w - co y w := map_sub (coh w) x y
theorem co_nsmul (n : ℕ) (x : E) (w : List ℕ) : co (n • x) w = n • co x w := map_nsmul (coh w) n x

theorem co_mul (x y : E) {w : List ℕ} (h : Adm w) :
    co (x*y) w = ∑ p ∈ splits w, co x p.1 * co y p.2 := by
  obtain ⟨a,rfl⟩ := con.mk'_surjective x
  obtain ⟨b,rfl⟩ := con.mk'_surjective y
  rw [← map_mul]
  change co ((a*b : A) : E) w = ∑ p ∈ splits w, co (a : E) p.1 * co (b : E) p.2
  rw [co_mk _ h,rd_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e := mem_splits.mp hp
  rw [co_mk _ (h.sub (e ▸ (List.prefix_append p.1 p.2).isInfix)),
    co_mk _ (h.sub (e ▸ (List.suffix_append p.1 p.2).isInfix))]

/-- A word as an element of the ring. -/
def word (w : List ℕ) : E := ((MonoidAlgebra.single (FreeMonoid.ofList w) (1 : ℤ) : A) : E)

theorem co_word (v : List ℕ) {w : List ℕ} (h : Adm w) : co (word v) w = if v = w then 1 else 0 := by
  rw [word,co_mk _ h,rd,MonoidAlgebra.coeff_single,Finsupp.single_apply]
  by_cases e : v = w
  · simp [e]
  · simp [e,Ne.symm e]

theorem co_one {w : List ℕ} (h : Adm w) : co 1 w = if [] = w then 1 else 0 := co_word [] h

/-- Only finitely many letters occur in an element. -/
theorem letters (x : E) : ∃ n, ∀ w, co x w ≠ 0 → ∀ a ∈ w, a < n := by
  obtain ⟨a,rfl⟩ := con.mk'_surjective x
  let S : Finset ℕ := a.coeff.support.biUnion fun w => (FreeMonoid.toList w).toFinset
  refine ⟨S.sup id + 1,fun w hw b hb => ?_⟩
  by_cases h : Adm w
  · have k : a.coeff (FreeMonoid.ofList w) ≠ 0 := by
      rwa [show con.mk' a = (a : E) from rfl,co_mk a h] at hw
    have m : b ∈ S := Finset.mem_biUnion.mpr
      ⟨_,Finsupp.mem_support_iff.mpr k,List.mem_toFinset.mpr hb⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) m)
  · exact (hw (co_not _ h)).elim

/-! ### Letters as factors -/

theorem word_letter {n : ℕ} : Adm [n] := by
  have := adm_mid (n := n) (u := []) (v := []) adm_nil adm_nil (by simp) (by simp)
  simpa using this

/-- Multiplication by a letter from the left. -/
theorem co_left (n : ℕ) (e : E) (a : ℕ) (w : List ℕ) :
    co (word [n] * e) (a :: w) = if a = n ∧ Adm (a :: w) then co e w else 0 := by
  by_cases h : Adm (a :: w)
  · have m : (([a],w) : List ℕ × List ℕ) ∈ splits (a :: w) := mem_splits.mpr rfl
    rw [co_mul _ _ h,Finset.sum_eq_single_of_mem _ m]
    · rw [co_word _ (h.sub ⟨[],w,rfl⟩)]
      by_cases k : a = n
      · simp [k,k ▸ h]
      · simp [k,Ne.symm k]
    · intro p hp ne
      by_cases q : Adm p.1
      · rw [co_word _ q]
        by_cases k : [n] = p.1
        · have e := mem_splits.mp hp
          rw [← k] at e
          obtain ⟨rfl,rfl⟩ := List.cons.inj e
          exact (ne (Prod.ext k.symm rfl)).elim
        · simp [k]
      · simp [co_not _ q]
  · simp [co_not _ h,h]

theorem co_left_nil (n : ℕ) (e : E) : co (word [n] * e) [] = 0 := by
  rw [co_mul _ _ adm_nil]
  refine Finset.sum_eq_zero fun p hp => ?_
  have e := List.append_eq_nil_iff.mp (mem_splits.mp hp)
  rw [e.1,co_word _ adm_nil]
  simp

/-- Multiplication by a letter from the right. -/
theorem co_right (n : ℕ) (e : E) (a : ℕ) (w : List ℕ) :
    co (e * word [n]) (w ++ [a]) = if a = n ∧ Adm (w ++ [a]) then co e w else 0 := by
  by_cases h : Adm (w ++ [a])
  · have m : ((w,[a]) : List ℕ × List ℕ) ∈ splits (w ++ [a]) := mem_splits.mpr rfl
    rw [co_mul _ _ h,Finset.sum_eq_single_of_mem _ m]
    · rw [co_word _ (h.sub ⟨w,[],by simp⟩)]
      by_cases k : a = n
      · simp [k,k ▸ h]
      · simp [k,Ne.symm k]
    · intro p hp ne
      by_cases q : Adm p.2
      · rw [co_word _ q]
        by_cases k : [n] = p.2
        · have e := mem_splits.mp hp
          rw [← k] at e
          obtain ⟨e1,e2⟩ := List.append_inj' e rfl
          exact (ne (Prod.ext e1 (by rw [← k,e2]))).elim
        · simp [k]
      · simp [co_not _ q]
  · simp [co_not _ h,h]

theorem co_right_nil (n : ℕ) (e : E) : co (e * word [n]) [] = 0 := by
  rw [co_mul _ _ adm_nil]
  refine Finset.sum_eq_zero fun p hp => ?_
  have e := List.append_eq_nil_iff.mp (mem_splits.mp hp)
  rw [e.2,co_word _ adm_nil]
  simp

/-- A word that does not begin with the letter has coefficient zero in a left multiple of it. -/
theorem co_left_zero {n : ℕ} (e : E) {w : List ℕ} (h : ∀ v, w ≠ n :: v) :
    co (word [n] * e) w = 0 := by
  cases w with
  | nil => exact co_left_nil n e
  | cons a w =>
    rw [co_left]
    exact ite_eq_right fun k => (h w (by rw [k.1])).elim

theorem co_right_zero {n : ℕ} (e : E) {w : List ℕ} (h : ∀ v, w ≠ v ++ [n]) :
    co (e * word [n]) w = 0 := by
  induction w using List.reverseRecOn with
  | nil => exact co_right_nil n e
  | append_singleton w a _ =>
    rw [co_right]
    exact ite_eq_right fun k => (h w (by rw [k.1])).elim

/-! ### Units -/

/-- The constant term is multiplicative. -/
def aug : E →* ℤ where
  toFun x := co x []
  map_one' := by rw [co_one adm_nil]; simp
  map_mul' x y := by
    rw [co_mul x y adm_nil]
    simp [splits]

theorem pow_co {x : E} {n : ℕ} (h0 : co x [] = 0) (hn : ∀ w, co x w ≠ 0 → ∀ a ∈ w, a < n) (k : ℕ) :
    ∀ w, co (x^k) w ≠ 0 → k ≤ w.length ∧ ∀ a ∈ w, a < n := by
  induction k with
  | zero =>
    intro w h
    by_cases l : Adm w
    · rw [pow_zero,co_one l] at h
      have : [] = w := by_contra fun ne => h (ite_eq_right ne)
      subst this
      simp
    · exact (h (co_not _ l)).elim
  | succ k ih =>
    intro w h
    have l : Adm w := by_contra fun l => h (co_not _ l)
    rw [pow_succ,co_mul _ _ l] at h
    obtain ⟨p,hp,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have e := mem_splits.mp hp
    obtain ⟨a1,a2⟩ := ih p.1 (left_ne_zero_of_mul ne)
    have b := hn p.2 (right_ne_zero_of_mul ne)
    have c : 0 < p.2.length := List.length_pos_iff.mpr fun z => by
      rw [z,h0,mul_zero] at ne
      exact ne rfl
    rw [← e,List.length_append]
    refine ⟨by omega,fun a ha => ?_⟩
    rcases List.mem_append.mp ha with k|k
    · exact a2 a k
    · exact b a k

/-- Elements without constant term are nilpotent. -/
theorem nilpotent {x : E} (h0 : co x [] = 0) : IsNilpotent x := by
  obtain ⟨n,hn⟩ := letters x
  refine ⟨2^n,ext fun w hw => ?_⟩
  rw [co_zero]
  by_contra ne
  obtain ⟨a,b⟩ := pow_co h0 hn _ w ne
  exact absurd (hw n w (List.infix_refl w) b) (by omega)

/-- The units with constant term one. -/
def U : Subgroup Eˣ := (Units.map aug).ker

/-- The coefficients of an element of the group. -/
def cf (u : U) (w : List ℕ) : ℤ := co ((u : Eˣ) : E) w

theorem cf_nil (u : U) : cf u [] = 1 := by
  have := MonoidHom.mem_ker.mp u.property
  exact congrArg Units.val this

theorem cf_one {w : List ℕ} (h : Adm w) : cf 1 w = if [] = w then 1 else 0 := co_one h

theorem cf_mul (u v : U) {w : List ℕ} (h : Adm w) :
    cf (u*v) w = ∑ p ∈ splits w, cf u p.1 * cf v p.2 := co_mul _ _ h

theorem cf_not (u : U) {w : List ℕ} (h : ¬ Adm w) : cf u w = 0 := co_not _ h

theorem cf_ext {u v : U} (h : ∀ w, Adm w → cf u w = cf v w) : u = v :=
  Subtype.ext (Units.ext (ext h))

theorem eq_one {u : U} (h : ∀ w, w ≠ [] → cf u w = 0) : u = 1 := by
  refine cf_ext fun w hw => ?_
  rw [cf_one hw]
  by_cases e : [] = w
  · rw [ite_eq_left e,← e,cf_nil]
  · rw [ite_eq_right e,h w (Ne.symm e)]

/-- Every element with constant term one is a unit. -/
theorem exists_unit {x : E} (h : co x [] = 0) : ∃ u : U, ((u : Eˣ) : E) = 1 + x := by
  obtain ⟨u,hu⟩ := (nilpotent h).isUnit_one_add
  refine ⟨⟨u,MonoidHom.mem_ker.mpr (Units.ext ?_)⟩,hu⟩
  change co (u : E) [] = 1
  rw [hu,co_add,h,co_one adm_nil]
  simp

/-- The element `1 + x` for a letter `x`. -/
def t (n : ℕ) : U := (exists_unit (x := word [n]) (by rw [co_word _ adm_nil]; simp)).choose

theorem t_val (n : ℕ) : ((t n : Eˣ) : E) = 1 + word [n] :=
  (exists_unit (x := word [n]) (by rw [co_word _ adm_nil]; simp)).choose_spec

/-! ### No abelian normal subgroup -/

theorem pow_form (x : E) (k : ℕ) : ∃ y : E, Commute y x ∧ (1+x)^k = 1 + k • x + x*(x*y) := by
  induction k with
  | zero => exact ⟨0,Commute.zero_left x,by simp⟩
  | succ k ih =>
    obtain ⟨y,c,e⟩ := ih
    refine ⟨k • 1 + y + y*x,?_,?_⟩
    · exact ((((Commute.one_left x).smul_left k).add_left c)).add_left (c.mul_left (Commute.refl x))
    · rw [pow_succ,e,succ_nsmul]
      have h : k • x = x * (k • 1 : E) := by rw [mul_smul_comm,mul_one]
      rw [h]
      noncomm_ring

theorem no_last {n : ℕ} {p w : List ℕ} (ne : w ≠ []) (hw : ∀ c ∈ w, c < n) (q : List ℕ) :
    p ++ n :: w ≠ q ++ [n] := by
  induction w using List.reverseRecOn with
  | nil => exact (ne rfl).elim
  | append_singleton w c _ =>
    intro e
    rw [show p ++ n :: (w ++ [c]) = (p ++ n :: w) ++ [c] by simp] at e
    have a := List.cons.inj (List.append_inj' e rfl).2
    exact absurd (hw c (by simp)) (by rw [a.1]; exact lt_irrefl n)

theorem no_first {n : ℕ} {p w : List ℕ} (ne : p ≠ []) (hp : ∀ c ∈ p, c < n) (q : List ℕ) :
    p ++ w ≠ n :: q := by
  cases p with
  | nil => exact (ne rfl).elim
  | cons c p =>
    intro e
    exact absurd (hp c (by simp)) (by rw [(List.cons.inj e).1]; exact lt_irrefl n)

/-- Let `v` be the conjugate of `u` by `(1 + x)^k` for a letter `x` that does not occur in `u`.
At words without `x` it has the coefficients of `u`. Its words with one letter `x`, next to a
nonempty word, are those of `k (u x - x u)`. -/
theorem conj_co {u v : U} {n k : ℕ} (hn : ∀ w, cf u w ≠ 0 → ∀ a ∈ w, a < n)
    (e : t n^k*v = u*t n^k) :
    (∀ w, (∀ a ∈ w, a < n) → cf v w = cf u w) ∧
    (∀ s w, w ≠ [] → (∀ a ∈ s, a < n) → (∀ a ∈ w, a < n) → Adm (s ++ n :: w) →
      cf v (s ++ n :: w) = if s = [] then -(k*cf u w) else 0) ∧
    ∀ s w, w ≠ [] → (∀ a ∈ s, a < n) → (∀ a ∈ w, a < n) → Adm (w ++ n :: s) →
      cf v (w ++ n :: s) = if s = [] then k*cf u w else 0 := by
  let x := word [n]
  let a : E := ((u : Eˣ) : E)
  let b : E := ((v : Eˣ) : E)
  obtain ⟨y,c,f⟩ := pow_form x k
  have g : (1 + k • x + x*(x*y))*b = a*(1 + k • x + x*(x*y)) := by
    have := congrArg (fun z : U => ((z : Eˣ) : E)) e
    simp only [Subgroup.coe_mul,Subgroup.coe_pow,Units.val_mul,Units.val_pow_eq_pow_val,
      t_val] at this
    rwa [f] at this
  have g' : b = a + k • (a*x) + a*y*x*x - k • (x*b) - x*(x*(y*b)) := by
    have r : a*(x*(x*y)) = a*y*x*x := by
      have : x*(x*y) = y*x*x := by rw [← c.eq,← mul_assoc,← c.eq]
      rw [this]
      noncomm_ring
    have l : (1 + k • x + x*(x*y))*b = b + k • (x*b) + x*(x*(y*b)) := by
      rw [add_mul,add_mul,one_mul,smul_mul_assoc]
      noncomm_ring
    have m : a*(1 + k • x + x*(x*y)) = a + k • (a*x) + a*y*x*x := by
      rw [mul_add,mul_add,mul_one,mul_smul_comm,r]
    rw [l,m] at g
    rw [← g]
    abel
  have main (w : List ℕ) : cf v w = cf u w + k*co (a*x) w + co (a*y*x*x) w - k*co (x*b) w
      - co (x*(x*(y*b))) w := by
    change co b w = co a w + _ + _ - _ - _
    conv_lhs => rw [g']
    rw [co_sub,co_sub,co_add,co_add,co_nsmul,co_nsmul,nsmul_eq_mul,nsmul_eq_mul]
  have zero {w : List ℕ} (h : n ∈ w) : cf u w = 0 := by
    by_contra ne
    exact absurd (hn w ne n h) (lt_irrefl n)
  have beg {w : List ℕ} (h : ∀ c ∈ w, c < n) (z : E) : co (x*z) w = 0 :=
    co_left_zero z fun v e => absurd (h n (by rw [e]; simp)) (lt_irrefl n)
  have fin {w : List ℕ} (h : ∀ c ∈ w, c < n) (z : E) : co (z*x) w = 0 :=
    co_right_zero z fun v e => absurd (h n (by rw [e]; simp)) (lt_irrefl n)
  refine ⟨fun w hw => ?_,fun s w ne hs hw ad => ?_,fun s w ne hs hw ad => ?_⟩
  · rw [main,fin hw,fin hw,beg hw,beg hw]
    ring
  · have last (z : E) : co (z*x) (s ++ n :: w) = 0 := co_right_zero z (no_last ne hw)
    rw [main,zero (by simp),last,last]
    by_cases h : s = []
    · subst h
      rw [List.nil_append] at ad ⊢
      rw [show x = word [n] from rfl,co_left,co_left,ite_eq_left ⟨rfl,ad⟩,ite_eq_left ⟨rfl,ad⟩,
        ite_eq_left rfl]
      rw [show co (word [n]*(y*b)) w = 0 from beg hw _]
      have : co b w = cf u w := by
        have := main w
        rw [fin hw,fin hw,beg hw,beg hw] at this
        change co b w = _ at this
        rw [this]
        ring
      rw [this]
      ring
    · have first (z : E) : co (x*z) (s ++ n :: w) = 0 := co_left_zero z (no_first h hs)
      rw [first,first,ite_eq_right h]
      ring
  · have first (z : E) : co (x*z) (w ++ n :: s) = 0 := co_left_zero z (no_first ne hw)
    rw [main,zero (by simp),first,first]
    by_cases h : s = []
    · subst h
      rw [show x = word [n] from rfl,co_right,co_right,ite_eq_left ⟨rfl,ad⟩,ite_eq_left ⟨rfl,ad⟩,
        ite_eq_left rfl]
      rw [show co (a*y*word [n]) w = 0 from fin hw _]
      change 0 + k*cf u w + 0 - k*0 - 0 = k*cf u w
      ring
    · have last (z : E) : co (z*x) (w ++ n :: s) = 0 := co_right_zero z (no_last h hs)
      rw [last,last,ite_eq_right h]
      ring

/-- An element that commutes with its conjugate by a power of `1 + x`, for a letter `x` that
does not occur in it, is trivial. In `u v` and `v u` compare the coefficients of `w x w`. -/
theorem trivial_of_conj {u v : U} {n k : ℕ} (hk : 0 < k) (hn : ∀ w, cf u w ≠ 0 → ∀ a ∈ w, a < n)
    (e : t n^k*v = u*t n^k) (c : u*v = v*u) : u = 1 := by
  obtain ⟨-,c1,c2⟩ := conj_co hn e
  refine eq_one fun w ne => ?_
  by_contra h
  have lw := hn w h
  have aw : Adm w := by_contra fun l => h (cf_not u l)
  have ad : Adm (w ++ n :: w) := adm_mid aw aw lw lw
  have zero {p : List ℕ} (m : n ∈ p) : cf u p = 0 := by
    by_contra q
    exact absurd (hn p q n m) (lt_irrefl n)
  have left : cf (u*v) (w ++ n :: w) = cf u w * -(k*cf u w) := by
    have m : ((w,n :: w) : List ℕ × List ℕ) ∈ splits (w ++ n :: w) := mem_splits.mpr rfl
    rw [cf_mul u v ad,Finset.sum_eq_single_of_mem _ m]
    · rw [show n :: w = [] ++ n :: w from rfl,c1 [] w ne (by simp) lw (by
        rw [List.nil_append]; exact ad.sub (List.suffix_append w _).isInfix),ite_eq_left rfl]
    · intro p hp np
      have q := mem_splits.mp hp
      rcases List.append_eq_append_iff.mp q with ⟨s,e1,e2⟩|⟨s,e1,e2⟩
      · -- the first factor is a proper beginning of `w`
        have ns : s ≠ [] := by
          rintro rfl
          exact np (Prod.ext (by simpa using e1.symm) (by simpa using e2))
        have ls : ∀ a ∈ s, a < n := fun a ha => lw a (by rw [e1]; simp [ha])
        rw [e2,c1 s w ne ls lw (ad.sub (by rw [← q,e2]; exact (List.suffix_append _ _).isInfix)),
          ite_eq_right ns,mul_zero]
      · cases s with
        | nil =>
          exact (np (Prod.ext (by simpa using e1) (by simpa using e2.symm))).elim
        | cons a s =>
          have : a = n := ((List.cons.inj e2).1).symm
          rw [e1,this,zero (by simp),zero_mul]
  have right : cf (v*u) (w ++ n :: w) = k*cf u w * cf u w := by
    have m : ((w ++ [n],w) : List ℕ × List ℕ) ∈ splits (w ++ n :: w) :=
      mem_splits.mpr (by simp)
    rw [cf_mul v u ad,Finset.sum_eq_single_of_mem _ m]
    · rw [c2 [] w ne (by simp) lw (ad.sub (by
        rw [show w ++ n :: w = (w ++ [n]) ++ w by simp]; exact (List.prefix_append _ _).isInfix)),
        ite_eq_left rfl]
    · intro p hp np
      have q := mem_splits.mp hp
      rcases List.append_eq_append_iff.mp q with ⟨s,e1,e2⟩|⟨s,e1,e2⟩
      · rw [e2,zero (by simp),mul_zero]
      · cases s with
        | nil =>
          rw [List.nil_append] at e2
          rw [← e2,zero (by simp),mul_zero]
        | cons a s =>
          obtain ⟨rfl,e3⟩ := List.cons.inj e2
          have ns : s ≠ [] := by
            rintro rfl
            exact np (Prod.ext e1 (by simpa using e3.symm))
          have ls : ∀ a ∈ s, a < n := fun a ha => lw a (by rw [e3]; simp [ha])
          rw [e1,c2 s w ne ls lw (ad.sub (by
            rw [← q,e1]; exact (List.prefix_append _ _).isInfix)),ite_eq_right ns,zero_mul]
  rw [c] at left
  rw [left] at right
  have z : (2*k : ℤ)*(cf u w * cf u w) = 0 := by linarith
  rcases mul_eq_zero.mp z with z|z
  · omega
  · exact h (mul_self_eq_zero.mp z)

/-- An abelian subgroup is trivial if it is normalized by some power of `1 + x` for each
letter `x`. -/
theorem trivial_of_norm (B : Subgroup U) (comm : ∀ a ∈ B, ∀ b ∈ B, a*b = b*a)
    (norm : ∀ n, ∃ k, 0 < k ∧ ∀ b ∈ B, (t n^k)⁻¹*b*t n^k ∈ B) : B = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  obtain ⟨n,hn⟩ := letters ((u : Eˣ) : E)
  obtain ⟨k,hk,h⟩ := norm n
  exact Subgroup.mem_bot.mpr
    (trivial_of_conj hk hn (by group) (comm _ hu _ (h u hu)))

/-- **Lemma 3.** An abelian normal subgroup of a subgroup of finite index is trivial. -/
theorem abelian_normal (V : Subgroup U) [V.FiniteIndex] (B : Subgroup V) [B.Normal]
    (comm : ∀ a ∈ B, ∀ b ∈ B, a*b = b*a) : B = ⊥ := by
  rw [← (Subgroup.map_injective V.subtype_injective).eq_iff,Subgroup.map_bot]
  refine trivial_of_norm _ ?_ fun n => ?_
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact congrArg V.subtype (comm a ha b hb)
  · obtain ⟨k,hk,-,h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := V)) (t n)
    refine ⟨k,hk,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    have := Subgroup.Normal.conj_mem b hb (⟨_,h⟩ : V)⁻¹
    rw [inv_inv] at this
    exact ⟨_,this,rfl⟩

/-! ### Short words -/

/-- If one factor has no nonempty words shorter than `l` and the other none shorter than `m`,
then the coefficients of the product at words shorter than `l + m` are the sums of the
coefficients. -/
theorem add_low {u v : U} {l m : ℕ} (hu : ∀ w, w ≠ [] → w.length < l → cf u w = 0)
    (hv : ∀ w, w ≠ [] → w.length < m → cf v w = 0) {w : List ℕ} (ne : w ≠ [])
    (h : w.length < l+m) (ad : Adm w) : cf (u*v) w = cf u w + cf v w := by
  have a : (([],w) : List ℕ × List ℕ) ∈ splits w := mem_splits.mpr rfl
  have b : ((w,[]) : List ℕ × List ℕ) ∈ splits w := mem_splits.mpr (List.append_nil w)
  rw [cf_mul u v ad,Finset.sum_eq_add_of_mem _ _ b a (by simp [ne])]
  · rw [cf_nil,cf_nil,mul_one,one_mul]
  · intro p hp q
    have e := mem_splits.mp hp
    have n1 : p.1 ≠ [] := fun z => q.2 (Prod.ext z (by rw [z] at e; simpa using e))
    have n2 : p.2 ≠ [] := fun z => q.1 (Prod.ext (by rw [z] at e; simpa using e) z)
    have len : p.1.length + p.2.length = w.length := by rw [← List.length_append,e]
    by_cases s : p.1.length < l
    · rw [hu _ n1 s,zero_mul]
    · rw [hv _ n2 (by omega),mul_zero]

/-- The elements with letters among the first `n` and without words shorter than `k`. -/
def low (n k : ℕ) (u : U) : Prop :=
  (∀ w, cf u w ≠ 0 → ∀ a ∈ w, a < n) ∧ ∀ w, w ≠ [] → w.length < k → cf u w = 0

theorem low_mul {n k : ℕ} {u v : U} (hu : low n k u) (hv : low n k v) : low n k (u*v) := by
  constructor
  · intro w h
    have ad : Adm w := by_contra fun l => h (cf_not _ l)
    rw [cf_mul u v ad] at h
    obtain ⟨p,hp,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    intro a ha
    rw [← mem_splits.mp hp] at ha
    rcases List.mem_append.mp ha with m|m
    · exact hu.1 _ (left_ne_zero_of_mul ne) a m
    · exact hv.1 _ (right_ne_zero_of_mul ne) a m
  · intro w ne h
    by_cases ad : Adm w
    · rw [add_low hu.2 hv.2 ne (by omega) ad,hu.2 w ne h,hv.2 w ne h,add_zero]
    · exact cf_not _ ad

theorem low_inv {n k : ℕ} {u : U} (hu : low n k u) : low n k u⁻¹ := by
  have rc : ∀ w : List ℕ, w ≠ [] → Adm w → cf u⁻¹ w =
      - ∑ p ∈ (splits w).erase ([],w), cf u p.1 * cf u⁻¹ p.2 := by
    intro w ne ad
    have a : (([],w) : List ℕ × List ℕ) ∈ splits w := mem_splits.mpr rfl
    have e := cf_mul u u⁻¹ ad
    rw [mul_inv_cancel,cf_one ad,ite_eq_right (Ne.symm ne),← Finset.add_sum_erase _ _ a,
      cf_nil,one_mul] at e
    linarith
  have part {w : List ℕ} {p : List ℕ × List ℕ} (hp : p ∈ (splits w).erase ([],w)) :
      p.1 ≠ [] ∧ p.1 ++ p.2 = w ∧ p.2.length < w.length := by
    obtain ⟨a,b⟩ := Finset.mem_erase.mp hp
    have e := mem_splits.mp b
    have ne : p.1 ≠ [] := fun z => a (Prod.ext z (by rw [z] at e; simpa using e))
    refine ⟨ne,e,?_⟩
    have := List.length_pos_iff.mpr ne
    rw [← e,List.length_append]
    omega
  constructor
  · intro w
    induction h : w.length using Nat.strong_induction_on generalizing w with
    | _ l ih =>
      intro ne a ha
      have ad : Adm w := by_contra fun l => ne (cf_not _ l)
      have nw : w ≠ [] := by rintro rfl; simp at ha
      rw [rc w nw ad,neg_ne_zero] at ne
      obtain ⟨p,hp,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
      obtain ⟨-,e,s⟩ := part hp
      rw [← e] at ha
      rcases List.mem_append.mp ha with m|m
      · exact hu.1 _ (left_ne_zero_of_mul ne) a m
      · exact ih _ (h ▸ s) p.2 rfl (right_ne_zero_of_mul ne) a m
  · intro w
    induction h : w.length using Nat.strong_induction_on generalizing w with
    | _ l ih =>
      intro ne s
      by_cases ad : Adm w
      · rw [rc w ne ad,neg_eq_zero]
        refine Finset.sum_eq_zero fun p hp => ?_
        obtain ⟨n1,e,-⟩ := part hp
        have len : p.1.length + p.2.length = w.length := by rw [← List.length_append,e]
        rw [hu.2 _ n1 (by omega),zero_mul]
      · exact cf_not _ ad

theorem low_one (n k : ℕ) : low n k 1 := by
  constructor
  · intro w h
    by_cases ad : Adm w
    · rw [cf_one ad] at h
      have : [] = w := by_contra fun e => h (ite_eq_right e)
      simp [← this]
    · exact (h (cf_not _ ad)).elim
  · intro w ne _
    by_cases ad : Adm w
    · rw [cf_one ad,ite_eq_right (Ne.symm ne)]
    · exact cf_not _ ad

/-- These elements form a subgroup. -/
def D (n k : ℕ) : Subgroup U where
  carrier := {u | low n k u}
  one_mem' := low_one n k
  mul_mem' := low_mul
  inv_mem' := low_inv

/-- Commutators with the elements in the first `n` letters raise the length by one. -/
theorem comm_low {n k : ℕ} {u v : U} (hu : u ∈ D n (k+1)) (hv : v ∈ D n 1) :
    u*v*u⁻¹*v⁻¹ ∈ D n (k+2) := by
  have hu' : low n 1 u := ⟨hu.1,fun w ne h => hu.2 w ne (by omega)⟩
  let c := u*v*u⁻¹*v⁻¹
  have hc : low n 1 c := low_mul (low_mul (low_mul hu' hv) (low_inv hu')) (low_inv hv)
  have e : c*(v*u) = u*v := by simp only [c]; group
  refine ⟨hc.1,fun w => ?_⟩
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ l ih =>
    intro ne s
    by_cases ad : Adm w
    · have a : cf (u*v) w = cf u w + cf v w := add_low hu.2 hv.2 ne (by omega) ad
      have b : cf (v*u) w = cf v w + cf u w := add_low hv.2 hu.2 ne (by omega) ad
      have d : cf (c*(v*u)) w = cf c w + cf (v*u) w :=
        add_low (l := l) (m := 1) (fun x nx hx => ih _ hx x rfl nx (by omega))
          (low_mul hv hu').2 ne (by omega) ad
      rw [e,a,b] at d
      change cf c w = 0
      linarith
    · exact cf_not _ ad

theorem D_bot (n : ℕ) : D n (2^n) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  refine Subgroup.mem_bot.mpr (eq_one fun w ne => ?_)
  by_contra h
  have ad : Adm w := by_contra fun l => h (cf_not _ l)
  exact h (hu.2 w ne (ad n w (List.infix_refl w) (hu.1 w h)))

/-- The elements in the first `n` letters form a nilpotent group. -/
theorem D_nilpotent (n : ℕ) : Group.IsNilpotent (D n 1) := by
  rw [Subgroup.nilpotent_iff_finite_descending_central_series]
  refine ⟨2^n,fun k => (D n (k+1)).subgroupOf (D n 1),⟨?_,?_⟩,?_⟩
  · exact Subgroup.subgroupOf_self _
  · intro u k hu v
    exact comm_low hu v.property
  · rw [eq_bot_iff]
    intro u hu
    have : (u : U) ∈ D n (2^n) := ⟨hu.1,fun w ne h => hu.2 w ne (by omega)⟩
    rw [D_bot] at this
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp this))

/-- **The group is locally nilpotent.** -/
theorem locally_nilpotent (H : Subgroup U) [Group.FG H] : Group.IsNilpotent H := by
  obtain ⟨S,hS,fin⟩ := Group.fg_iff.mp ‹Group.FG H›
  choose n hn using fun u : U => letters ((u : Eˣ) : E)
  let N := fin.toFinset.sup fun h : H => n h
  have gen : Subgroup.closure S ≤ (D N 1).subgroupOf H := by
    rw [Subgroup.closure_le]
    intro u hu
    refine ⟨fun w h a ha => (hn u w h a ha).trans_le
      (Finset.le_sup (f := fun h : H => n h) (fin.mem_toFinset.mpr hu)),fun w ne h => ?_⟩
    exact (ne (List.length_eq_zero_iff.mp (by omega))).elim
  have le : H ≤ D N 1 := fun u hu => gen (hS ▸ Subgroup.mem_top (⟨u,hu⟩ : H))
  have := D_nilpotent N
  exact (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe le)).mp
    (Subgroup.isNilpotent (H.subgroupOf (D N 1)))

/-- **The group is torsion-free.** -/
theorem torsion_free {u : U} {m : ℕ} (hm : 0 < m) (h : u^m = 1) : u = 1 := by
  refine eq_one fun w => ?_
  induction e : w.length using Nat.strong_induction_on generalizing w with
  | _ l ih =>
    intro ne
    by_cases ad : Adm w
    · have lo : ∀ x, x ≠ [] → x.length < l → cf u x = 0 := fun x nx hx => ih _ hx x rfl nx
      have pos : 0 < l := e ▸ List.length_pos_iff.mpr ne
      have pw (i : ℕ) : (∀ x, x ≠ [] → x.length < l → cf (u^i) x = 0) ∧
          cf (u^i) w = i*cf u w := by
        induction i with
        | zero =>
          rw [pow_zero]
          exact ⟨(low_one 0 l).2,by rw [cf_one ad,ite_eq_right (Ne.symm ne)]; simp⟩
        | succ i ih =>
          rw [pow_succ]
          refine ⟨fun x nx hx => ?_,?_⟩
          · by_cases ax : Adm x
            · rw [add_low ih.1 lo nx (by omega) ax,ih.1 x nx hx,lo x nx hx,add_zero]
            · exact cf_not _ ax
          · rw [add_low ih.1 lo ne (by omega) ad,ih.2]
            push_cast
            ring
      have k := (pw m).2
      rw [h,cf_one ad,ite_eq_right (Ne.symm ne)] at k
      rcases mul_eq_zero.mp k.symm with z|z
      · omega
      · exact z
    · exact cf_not _ ad

instance : Countable U := by
  have : Countable (FreeMonoid ℕ) :=
    Function.Injective.countable (f := FreeMonoid.toList) fun _ _ h => FreeMonoid.ext h
  have : Function.Injective fun a : A => a.coeff := fun a b h => MonoidAlgebra.ext h
  have : Countable A := this.countable
  have : Countable E := con.mk'_surjective.countable
  have : Countable Eˣ := Units.val_injective.countable
  infer_instance

theorem t_ne (n : ℕ) : t n ≠ 1 := by
  intro h
  have a : cf (t n) [n] = 1 := by
    rw [cf,t_val,co_add,co_one word_letter,co_word _ word_letter]
    simp
  rw [h,cf_one word_letter] at a
  simp at a

/-- A solvable normal subgroup of a subgroup of finite index is trivial. -/
theorem solvable_normal (V : Subgroup U) [V.FiniteIndex] (B : Subgroup V) [B.Normal]
    (h : Group.IsSolvable B) : B = ⊥ := by
  obtain ⟨n,C,ab⟩ := Factors.solvable h
  have down (i : ℕ) : i ≤ n → C.S (n-i) = ⊥ := by
    induction i with
    | zero => exact fun _ => C.bot
    | succ i ih =>
      intro hi
      have e := ih (by omega)
      refine abelian_normal V _ fun a ha b hb => ?_
      have := ab (n-(i+1)) a ha b hb
      rw [show n-(i+1)+1 = n-i by omega,e] at this
      exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp this)
  have := down n le_rfl
  rwa [Nat.sub_self,C.top] at this

/-- A subgroup of finite index is not trivial. -/
theorem finite_index_ne (V : Subgroup U) [V.FiniteIndex] : ∃ v : V, v ≠ 1 := by
  obtain ⟨k,hk,-,h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := V)) (t 0)
  exact ⟨⟨_,h⟩,fun e => t_ne 0 (torsion_free hk (congrArg Subtype.val e))⟩

/-- No subgroup of finite index is solvable. -/
theorem not_solvable (V : Subgroup U) [V.FiniteIndex] : ¬ Group.IsSolvable V := by
  intro h
  have : Group.IsSolvable (⊤ : Subgroup V) := inferInstance
  have e := solvable_normal V ⊤ this
  obtain ⟨v,hv⟩ := finite_index_ne V
  exact hv (Subgroup.mem_bot.mp (e ▸ Subgroup.mem_top v))

/-- Let `φ` map a group onto a subgroup of finite index in `U`. Then the group has no ascending
chain of normal subgroups, transfinite or not, in which every term is contained in the join of the
earlier ones or has an abelian or periodic factor over an earlier one. -/
theorem no_chain {V : Subgroup U} [V.FiniteIndex] {G : Type*} [Group G] (φ : G →* V)
    (surj : Function.Surjective φ) {I : Type*} [LinearOrder I] [WellFoundedLT I]
    (H : I → Subgroup G) (nm : ∀ i, (H i).Normal)
    (step : ∀ j, (H j ≤ ⨆ i, ⨆ _ : i < j, H i) ∨
      ∃ i < j, (∀ a ∈ H j, ∀ b ∈ H j, ⁅a,b⁆ ∈ H i) ∨ ∀ a ∈ H j, ∃ m, 0 < m ∧ a^m ∈ H i)
    (top : ⨆ i, H i = ⊤) : False := by
  have all (j : I) : H j ≤ φ.ker := by
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      rcases step j with s|⟨i,hi,s⟩
      · exact s.trans (iSup_le fun i => iSup_le fun hi => ih i hi)
      · have := nm j
        have : ((H j).map φ).Normal := Subgroup.Normal.map (nm j) φ surj
        rcases s with s|s
        · rw [← Subgroup.map_eq_bot_iff]
          refine abelian_normal V _ ?_
          rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
          have k := MonoidHom.mem_ker.mp (ih i hi (s a ha b hb))
          rw [map_commutatorElement] at k
          exact commutatorElement_eq_one_iff_mul_comm.mp k
        · intro a ha
          obtain ⟨m,hm,k⟩ := s a ha
          have k := MonoidHom.mem_ker.mp (ih i hi k)
          rw [map_pow] at k
          exact MonoidHom.mem_ker.mpr (Subtype.ext (torsion_free hm (congrArg Subtype.val k)))
  obtain ⟨v,hv⟩ := finite_index_ne V
  obtain ⟨g,hg⟩ := surj v
  have : g ∈ φ.ker := (top ▸ iSup_le all : (⊤ : Subgroup G) ≤ φ.ker) (Subgroup.mem_top g)
  exact hv (hg ▸ MonoidHom.mem_ker.mp this)

end NilpotentQuotients.Words
