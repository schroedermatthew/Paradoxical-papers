import Paper6.MarkActualGreedy

/-! # How far the lower color passes can depend on the new centers (§9) -/

noncomputable section
namespace Paper6.Greedy
open Classical Finset Filter Topology Paper5 Paper5.Reduction Paper5.Reduction.Shapes
open scoped Pointwise

variable {Γ B : Type} [Group Γ] [MulAction Γ B] [TopologicalSpace B]
  [CompactSpace B] [T2Space B] [ZeroDimensionalSpace B] [ContinuousConstSMul Γ B]
  {S : Finset Γ} {D : Proper S} {hf : Paper1.IsFreeAction Γ B}
  {J K : ℕ → Shape Γ} {E F : ℕ → Set B} {n m i : ℕ}
  {P Q : Set (Mark Γ)} {b : B} {x : Γ}

def radius (J : ℕ → Shape Γ) (n : ℕ) := (range n).sup fun j => (J j).diam

def cost (D : Proper S) (J : ℕ → Shape Γ) (n m : ℕ) :=
  ∑ i ∈ range m, (reach D (J i).R + (J i).R + radius J n)

/-- The last scale's radius never enters this bound. The two diameters
allow passage from centers to descendants and from descendants to holes. -/
def spread (D : Proper S) (J : ℕ → Shape Γ) (n : ℕ) :=
  cost D J (n+1) n + radius J (n+1) + radius J (n+1)

def Agree (D : Proper S) (P Q : Set (Mark Γ)) (x : Γ) (r : ℕ) :=
  ∀ p : Mark Γ, D.d x p.1 ≤ r → (p ∈ P ↔ p ∈ Q)

variable {r : ℕ}

theorem dist_desc (hr : Geometry D J n) {v : Γ} {p : Mark Γ}
    (hp : p.2 < n) (e : (v,i) ∈ branch J p.2 p.1) :
    D.d p.1 v ≤ radius J n := by
  obtain ⟨le,sub⟩ := hr.branch hp e
  exact (hr.rad hp (sub (hr.center (le.trans_lt hp) v))).trans
    (le_sup (f := fun t => (J t).diam) (mem_range.mpr hp))

theorem agree_desc (hr : Geometry D J n) (hp : Bounded P n) (hq : Bounded Q n)
    (h : Agree D P Q x (r + radius J n)) (v : Γ) (hv : D.d x v ≤ r) (i : ℕ) :
    v ∈ descendants J P i ↔ v ∈ descendants J Q i := by
  have close (p : Mark Γ) (e : (v,i) ∈ branch J p.2 p.1) (lt : p.2 < n) :
      p ∈ P ↔ p ∈ Q :=
    h p ((D.triangle x v _).trans
      (Nat.add_le_add hv ((D.symm _ _).trans_le (dist_desc hr lt e))))
  exact ⟨fun ⟨p,hp',e⟩ => ⟨p,(close p e (hp _ hp')).mp hp',e⟩,
    fun ⟨p,hq',e⟩ => ⟨p,(close p e (hq _ hq')).mpr hq',e⟩⟩

theorem agree_pass (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J n)
    (hp : Bounded P n) (hq : Bounded Q n)
    (h : Agree D P Q x (r + (reach D (J i).R + (J i).R + radius J n)))
    (E : ℕ → Set B) (b : B) :
    Agree D (add P i (layer D hf J E i b P)) (add Q i (layer D hf J E i b Q)) x r := by
  have desc := agree_desc hr hp hq (r := r + reach D (J i).R + (J i).R)
    (x := x) (by rw [add_assoc r]; convert h using 1; omega)
  intro p dp
  refine or_congr (h p (by omega)) (and_congr Iff.rfl ?_)
  refine pick_local D hf _ _ _ _ _ fun y dy => and_congr Iff.rfl ?_
  rw [fresh_iff,fresh_iff]
  apply not_congr
  have eq (g) (d : D.d y g ≤ (J i).R) := desc g
    ((D.triangle _ y _).trans (Nat.add_le_add
      ((D.triangle x p.1 _).trans (Nat.add_le_add dp dy)) d)) i
  exact ⟨fun ⟨g,a,d⟩ => ⟨g,(eq _ d).mp a,d⟩,fun ⟨g,a,d⟩ => ⟨g,(eq _ d).mpr a,d⟩⟩

theorem agree_all (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J n)
    (hp : Bounded P n) (hq : Bounded Q n) (le : m ≤ n)
    (h : Agree D P Q x (r + cost D J n m)) (E : ℕ → Set B) (b : B) :
    Agree D (descend D hf J E b m P) (descend D hf J E b m Q) x r := by
  induction m generalizing P Q with
  | zero => simpa [descend,cost] using h
  | succ i ih =>
    apply ih (bound_add hp le _) (bound_add hq le _) (Nat.le_of_succ_le le)
    apply agree_pass hf hr hp hq
    rwa [show cost D J n (i+1) = cost D J n i + _ from sum_range_succ _ _,← add_assoc] at h

def run (D : Proper S) (hf : Paper1.IsFreeAction Γ B) (J : ℕ → Shape Γ)
    (E : ℕ → Set B) (n : ℕ) (b : B) (P : Set (Mark Γ)) :=
  descendants J (descend D hf J E b n P)

theorem agree_run (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J (n+1))
    (hp : Bounded P (n+1)) (hq : Bounded Q (n+1))
    (h : Agree D P Q x (spread D J n)) (E : ℕ → Set B) (b : B)
    (v : Γ) (dv : D.d x v ≤ radius J (n+1)) (i : ℕ) :
    v ∈ run D hf J E n b P i ↔ v ∈ run D hf J E n b Q i := by
  refine agree_desc hr (bound_descend D hf J E b hp (Nat.le_succ _))
    (bound_descend D hf J E b hq (Nat.le_succ _)) ?_ v dv i
  apply agree_all hf hr hp hq (Nat.le_succ _)
  rw [show radius J (n+1) + radius J (n+1) + cost D J (n+1) n = spread D J n by
    unfold spread; omega]
  exact h

theorem hole_radius (hr : Geometry D J n) {g : Γ} (hi : i < n) (hx : x ∈ hole J g i) :
    D.d x g ≤ radius J n :=
  (D.symm x g).trans_le ((hr.rad hi hx).trans
    (le_sup (f := fun t => (J t).diam) (mem_range.mpr hi)))

omit [Group Γ] in
theorem bounded_single (g : Γ) (n : ℕ) : Bounded {(g,n)} (n+1) := by
  rintro _ rfl
  exact Nat.lt_succ_self _

/-- Repeating the passes below a single new mark can only change
marks whose centers lie in a fixed finite ball. -/
theorem single_far (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J (n+1))
    (E : ℕ → Set B) (b : B) (v : Γ) (far : spread D J n < D.d 1 v) (i : ℕ) :
    v ∈ single D hf J E n b i ↔ v ∈ marks D hf J E n b i := by
  refine agree_run hf hr (bounded_single 1 n) (by simp [Bounded]) (x := v) ?_ E b v
    (by rw [D.self]; omega) i
  intro p dp
  exact iff_of_false (fun e => by
    obtain rfl := Set.mem_singleton_iff.mp e
    rw [D.symm] at dp
    exact far.not_ge dp) (by simp)

theorem run_shift {Z : Type} [MulAction Γ Z] (D : Proper S) (hf : Paper1.IsFreeAction Γ B)
    (J : ℕ → Shape Γ) (E : ℕ → Set B) (n : ℕ) (p : Z → B)
    (ep : ∀ (g : Γ) z, p (g • z) = g • p z) (A : Z → Set (Mark Γ))
    (ea : ∀ (g : Γ) z x j, (x,j) ∈ A (g • z) ↔ (g⁻¹*x,j) ∈ A z)
    (g : Γ) (z : Z) (v : Γ) (i : ℕ) :
    v ∈ run D hf J E n (p (g • z)) (A (g • z)) i ↔
      g⁻¹*v ∈ run D hf J E n (p z) (A z) i := by
  induction n generalizing A v i with
  | zero => exact descendants_shift J ea g z v i
  | succ n ih =>
    apply ih (fun z => add (A z) n (layer D hf J E n (p z) (A z))) _ _ _
    intro g z x j
    refine or_congr (ea _ _ _ _) (and_congr Iff.rfl ?_)
    change x ∈ layer D hf J E n (p (g • z)) (A (g • z)) ↔
      g⁻¹*x ∈ layer D hf J E n (p z) (A z)
    rw [ep]
    apply pick_shift
    exact fun y => and_congr (sites_shift g (p z) n y) (move_fresh D J ea n g z y)

theorem marks_shift (D : Proper S) (hf : Paper1.IsFreeAction Γ B)
    (J : ℕ → Shape Γ) (E : ℕ → Set B) (n : ℕ) (g : Γ) (b : B) (i : ℕ) (v : Γ) :
    v ∈ marks D hf J E n (g • b) i ↔ g⁻¹*v ∈ marks D hf J E n b i :=
  run_shift D hf J E n id (fun _ _ => rfl) (fun _ => ∅) (by simp) g b v i

theorem single_shift (D : Proper S) (hf : Paper1.IsFreeAction Γ B)
    (J : ℕ → Shape Γ) (E : ℕ → Set B) (n : ℕ) (g : Γ) (b : B) (i : ℕ) (v : Γ) :
    v ∈ run D hf J E n b {(g,n)} i ↔ g⁻¹*v ∈ single D hf J E n (g⁻¹ • b) i := by
  have eq := run_shift D hf J E n (Prod.fst : B × Γ → B) (fun _ _ => rfl)
    (fun z => {(z.2,n)}) (by
      intro a z x j
      change (x,j) ∈ ({(a*z.2,n)} : Set (Mark Γ)) ↔ _
      simp [inv_mul_eq_iff_eq_mul]) g (g⁻¹ • b,1) v i
  change v ∈ run D hf J E n (g • g⁻¹ • b) {(g*1,n)} i ↔ _ at eq
  rw [smul_inv_smul,mul_one] at eq
  exact eq

omit [Group Γ] in
theorem bounded_top (T : Set Γ) (n : ℕ) : Bounded (add ∅ n T) (n+1) :=
  bound_add (by simp [Bounded]) (Nat.lt_succ_self _) T

/-- Outside the insertion balls all marks whose holes contain x agree with
the old marks. In particular this applies to all incident-edge tests at x. -/
theorem far (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J (n+1))
    (E : ℕ → Set B) {ρ : ℕ} (lo : spread D J n ≤ ρ)
    (out : ∀ g ∈ top D hf J E n b, ρ < D.d x g) (hi : i ≤ n) {a : Γ}
    (hx : x ∈ hole J a i) :
    a ∈ marks D hf J E (n+1) b i ↔ a ∈ marks D hf J E n b i := by
  refine agree_run hf hr (bounded_top _ _) (by simp [Bounded]) ?_ E b a
    (hole_radius hr (Nat.lt_succ_of_le hi) hx) i
  intro p dp
  refine iff_of_false ?_ (by simp)
  rintro (h|⟨_,mem⟩)
  · contradiction
  exact (out p.1 mem).not_ge (dp.trans lo)

/-- Near a selected center the complete list of holes containing x
is exactly that for the translated single insertion. -/
theorem near (hf : Paper1.IsFreeAction Γ B) (hr : Geometry D J (n+1))
    (E : ℕ → Set B) {ρ : ℕ} (lo : spread D J n ≤ ρ) (sep : 2*ρ ≤ (J n).R)
    {g : Γ} (hg : g ∈ top D hf J E n b) (dx : D.d x g ≤ ρ)
    (hi : i ≤ n) {a : Γ} (hx : x ∈ hole J a i) :
    a ∈ marks D hf J E (n+1) b i ↔ g⁻¹*a ∈ single D hf J E n (g⁻¹ • b) i := by
  rw [← single_shift]
  refine agree_run hf hr (bounded_top _ _) (bounded_single _ _) ?_ E b a
    (hole_radius hr (Nat.lt_succ_of_le hi) hx) i
  rintro ⟨p,j⟩ dp
  constructor
  · rintro (h|⟨e,mem⟩)
    · contradiction
    have eq : p = g := by
      by_contra ne
      have gt := pick_sep D hf _ b (available D J E n b ∅) p mem g hg ne
      have tr := D.triangle p x g
      rw [D.symm p x] at tr
      change D.d x p ≤ _ at dp
      omega
    exact Set.mem_singleton_iff.mpr (Prod.ext eq e)
  intro e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp e)
  exact .inr ⟨rfl,hg⟩

end Paper6.Greedy
