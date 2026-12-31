import Paper7.BarrierDistance

/-! # Paper 7 §12.5. Binary records in one orbit

Each bit occupies a triangular excursion of length 2B, with B one larger
than the error constant. The parent rule below must agree on types, not
necessarily on the actual vertices of the interior.
-/

open MeasureTheory Function

namespace Paper7.Barrier

def pulse (B : ℕ) (bits : ℕ → Bool) (j : ℕ) : ℕ :=
  if bits (j / (2*B)) then min (j % (2*B)) (2*B - j % (2*B)) else 0

theorem phase {B : ℕ} (hB : 0 < B) (bits : ℕ → Bool) (i r : ℕ) (hr : r < 2*B) :
    pulse B bits (r + 2*B*i) = if bits i then min r (2*B-r) else 0 := by
  have e : (r + 2*B*i) / (2*B) = i := by
    rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hr,zero_add]
  rw [pulse,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

theorem pulse_profile {B : ℕ} (hB : 0 < B) (bits : ℕ → Bool) :
    Profile (pulse B bits) := by
  constructor
  · simp [pulse]
  intro j
  let i := j/(2*B)
  let r := j%(2*B)
  have hr : r < 2*B := Nat.mod_lt _ (by omega)
  have he : j = r + 2*B*i := (Nat.mod_add_div j (2*B)).symm
  rw [he,phase hB bits i r hr]
  rcases lt_or_eq_of_le (show r+1 ≤ 2*B by omega) with h | h
  · rw [show r + 2*B*i + 1 = r+1 + 2*B*i by omega,phase hB bits i (r+1) h]
    split <;> omega
  · rw [show r + 2*B*i + 1 = 0 + 2*B*(i+1) by rw [Nat.mul_succ]; omega,
        phase hB bits (i+1) 0 (by omega)]
    split_ifs <;> omega

theorem pulse_test {K : ℕ} (bits : ℕ → Bool) (j m : ℕ)
    (lo : pulse (K+1) bits (K+1 + 2*(K+1)*j) + 1 ≤ m)
    (hi : m ≤ pulse (K+1) bits (K+1 + 2*(K+1)*j) + K) :
    K < m ↔ bits j = true := by
  rw [phase (by omega) _ _ _ (by omega)] at lo hi
  rw [show 2*(K+1)-(K+1) = K+1 by omega,min_self] at lo hi
  by_cases e : bits j = true
  · rw [ite_eq_left e] at lo
    exact iff_of_true (by omega) e
  · rw [ite_eq_right e] at hi
    exact iff_of_false (by omega) e

variable {C Y : Type} {step : C → Y → Y} {d : Y → ℕ} {K : ℕ}

/-- One starting point works for every infinite bit sequence. -/
theorem Tracks.binary (h : Tracks step d K) :
    ∃ x, ∀ bits : ℕ → Bool, ∃ y : ℕ → Y, y 0 = x ∧
      (∀ j, ∃ i, step i (y j) = y (j+1)) ∧
      ∀ j, K < d (y (K+1 + 2*(K+1)*j)) ↔ bits j = true := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x,fun bits => ?_⟩
  obtain ⟨y,hy,hs,hb⟩ := hx _ (pulse_profile (B := K+1) (by omega) bits)
  exact ⟨y,hy,hs,fun j => pulse_test bits j _ (hb _).1 (hb _).2⟩

/-- A word of length j reaches the endpoint of a walk of length j. -/
theorem word_to {y : ℕ → Y} (h : ∀ j, ∃ i, step i (y j) = y (j+1)) (j : ℕ) :
    ∃ w : List C, w.length = j ∧ w.foldr step (y 0) = y j := by
  induction j with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ j ih =>
    obtain ⟨w,hw,he⟩ := ih
    obtain ⟨i,hi⟩ := h j
    exact ⟨i::w,by simp [hw],by rw [List.foldr_cons,he,hi]⟩

variable {Ω : Type} [MeasurableSpace Ω] [Fintype C] {μ : Measure Ω}
  {L : InteriorLaw C μ}

namespace Interior

variable (T : Interior L step d K)

/-- A parent step drops the last bit of the type (stored at the front). -/
def Reads (P : Y → Y) : Prop :=
  ∀ x, T.word x ≠ [] → ∃ i, T.word (L.turn i x) = (T.word x).tail ∧
    T.pt (L.turn i x) = P (T.pt x)

theorem retrace {P : Y → Y} (hP : T.Reads P) {x : Ω} (hx : L.Safe x)
    (a : ℕ → ℕ) (r j : ℕ) :
    ∃ y, L.Safe y ∧ T.pt y = P^[r] (T.pt (T.follow x a (j+r))) ∧
      T.word y = T.word (T.follow x a j) := by
  induction r generalizing j with
  | zero => exact ⟨_,T.follow_safe hx a j,rfl,rfl⟩
  | succ r ih =>
    obtain ⟨y,hy,hz,hw⟩ := ih (j+1)
    rw [follow,T.append] at hw
    obtain ⟨i,hi,he⟩ := hP y (by rw [hw]; simp)
    refine ⟨_,hy.reroot i,?_,?_⟩
    · rw [he,hz,iterate_succ_apply',show j+1+r=j+(r+1) by omega]
    · rw [hi,hw,List.tail_cons]

/-- Read a prescribed finite binary word backwards, with a single parent
map shared by every word and length. -/
theorem records [IsProbabilityMeasure μ] (hd : GraphDistance step d)
    (P : Y → Y) (hP : T.Reads P) :
    ∃ x : Y, ∀ m : ℕ, ∃ f : (Fin m → Bool) → Y, Injective f ∧
      (∀ b, ∃ w : List C, w.length = 2*(K+3)*m ∧ w.foldr step x = f b) ∧
      ∀ b (i : Fin m), K+2 < d (P^[K+3 + 2*(K+3)*(m-1-i.val)] (f b)) ↔ b i = true := by
  obtain ⟨x,hx,h⟩ := T.empty_type
  refine ⟨T.pt x,fun m => ?_⟩
  let bits := fun (b : Fin m → Bool) (j : ℕ) => if hj : j < m then b ⟨j,hj⟩ else false
  let a := fun b => pulse (K+3) (bits b)
  let f := fun b => T.pt (T.follow x (a b) (2*(K+3)*m))
  have record (b) (i : Fin m) :
      K+2 < d (P^[K+3 + 2*(K+3)*(m-1-i.val)] (f b)) ↔ b i = true := by
    let j := K+3 + 2*(K+3)*i.val
    let r := K+3 + 2*(K+3)*(m-1-i.val)
    have len : j+r = 2*(K+3)*m := by
      have e : i.val + (m-1-i.val) + 1 = m := by omega
      have mul := congrArg (fun z => 2*(K+3)*z) e
      rw [Nat.mul_add,Nat.mul_add] at mul
      unfold j r
      omega
    obtain ⟨y,hy,he,hw⟩ := T.retrace hP hx (a b) r j
    rw [len] at he
    change K+2 < d (P^[r] (T.pt (T.follow x (a b) (2*(K+3)*m)))) ↔ _
    rw [← he]
    have ha : Profile (a b) := pulse_profile (by omega) _
    have lo := T.lower hd y hy
    have hi := T.upper hd y hy
    rw [hw,(T.follow_label h ha j).1] at lo hi
    unfold parityLift at lo hi
    have low : a b j + 1 ≤ d (T.pt y) := by omega
    have high : d (T.pt y) ≤ a b j + (K+2) := by omega
    have test := pulse_test (K := K+2) (bits b) i.val _ low high
    simpa [bits,i.isLt] using test
  refine ⟨f,?_,fun b => word_to (T.follows x (a b)) _,record⟩
  intro b b' eq
  funext i
  have he := record b i
  rw [eq,record b' i] at he
  exact Bool.eq_iff_iff.mpr he.symm

end Interior
end Paper7.Barrier
