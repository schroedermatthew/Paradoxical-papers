import Paper5.ShapeEnlarge

/-! # Appending a scale with arbitrarily large spacing (§12.2) -/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset
variable {G : Type} [Group G] {S : Finset G} {D : Proper S}
  {J K : ℕ → Shape G} {M : ℕ → Set G} {n m : ℕ} {C l η l₀ : ℝ}

omit [Group G] in
theorem Q_eq (e : ∀ i < n, K i = J i) (le : m ≤ n) : Q K m = Q J m :=
  Finset.sum_congr rfl fun i hi => congrArg Shape.q (e i ((mem_range.mp hi).trans_le le))

theorem ListOK.transfer (e : ∀ i < n, K i = J i) (le : m ≤ n)
    {B : Finset G} {Λ : Finset (Mark G)} (h : ListOK J m B Λ) : ListOK K m B Λ := by
  intro g i hi
  obtain ⟨lt,sub,he⟩ := h g i hi
  refine ⟨lt,?_,?_⟩
  · rwa [hole,e i (lt.trans_le le)]
  · rwa [e i (lt.trans_le le)]

theorem Covered.transfer (e : ∀ i < n, K i = J i) (le : m ≤ n)
    {B : Finset G} {Λ : Finset (Mark G)} (h : Covered D J m B Λ) : Covered D K m B Λ := by
  intro i hi
  rw [e i (hi.trans_le le)]
  exact h _ hi

theorem Ready.transfer (e : ∀ i < n, K i = J i) (h : Ready D J C l n) :
    Ready D K C l n := by
  constructor
  · intro i hi; rw [e i hi]; exact h.one _ hi
  · intro i hi; rw [e i hi]; exact h.good _ hi
  · intro i hi; rw [e i hi]; exact h.diam _ hi
  · intro i hi; rw [e i hi]; exact (h.inner _ hi).transfer e hi.le
  · intro i hi; rw [e i hi]; exact h.pos _ hi
  · intro i hi; rw [e i hi]; exact h.a_bound _ hi
  · intro i hi; rw [e i hi]; exact h.b_bound _ hi
  · intro i hi; rw [e i hi]; exact h.a_gap _ hi
  · intro i hi; rw [e i hi]; exact h.b_gap _ hi
  · intro i j hij hj; rw [e i (hij.trans_lt hj),e j hj]; exact h.mono i j hij hj
  · intro i hi; rw [e i hi,Q_eq e hi.le]; exact h.radius _ hi
  · intro i hi; rw [width,e i hi,Q_eq e hi.le]; exact h.size _ hi

theorem Ready.succ (h : Ready D J C l n)
    (one : 1 ∈ (J n).B) (good : Good S C l (J n).B)
    (diam : ∀ a ∈ (J n).B, ∀ b ∈ (J n).B, D.d a b ≤ (J n).diam)
    (inner : ListOK J n (J n).B (J n).inner)
    (pos : 0 < (J n).δ)
    (a_bound : C * S.card * (J n).B.card ≤ (J n).δ * (J n).a)
    (b_bound : C * S.card ≤ (J n).δ * (J n).b)
    (a_gap : 2*(J n).a ≤ (J n).L)
    (b_gap : 2*(J n).b+1 ≤ (J n).L)
    (mono : ∀ i < n, (J i).L ≤ (J n).L)
    (radius : T (J n) + Q J n + (J n).a + (J n).diam ≤ (J n).R)
    (size : (J n).q = width J n + (J n).diam + (J n).a) :
    Ready D J C l (n+1) := by
  have lift (P : ℕ → Prop) (old : ∀ i < n, P i) (new : P n) :
      ∀ i < n+1, P i := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|e
    · exact old i h
    · exact e.symm ▸ new
  refine ⟨lift _ h.one one,lift _ h.good good,lift _ h.diam diam,lift _ h.inner inner,
    lift _ h.pos pos,lift _ h.a_bound a_bound,lift _ h.b_bound b_bound,lift _ h.a_gap a_gap,
    lift _ h.b_gap b_gap,?_,lift _ h.radius radius,lift _ h.size size⟩
  intro i j hij hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|e
  · exact h.mono _ _ hij lt
  · subst j
    rcases Nat.lt_or_eq_of_le hij with lt|eq
    · exact mono i lt
    · rw [eq]

theorem choose_shape (hr : Ready D J C l n) {B : Finset G} {Λ : Finset (Mark G)}
    (hone : 1 ∈ B) (hg : Good S C l B) (hok : ListOK J n B Λ)
    (δ : ℝ) (hδ : 0 < δ) (Lmin Rmin : ℕ) :
    ∃ K : ℕ → Shape G, (∀ i < n, K i = J i) ∧ Ready D K C l (n+1) ∧
      (K n).B = B ∧ (K n).inner = Λ ∧ (K n).δ = δ ∧
      Lmin ≤ (K n).L ∧ Rmin ≤ (K n).R ∧
      ∃ x ∈ B, ∃ y ∈ B, D.d x y = (K n).diam := by
  obtain ⟨a,ha⟩ := exists_nat_ge (C * S.card * B.card / δ)
  obtain ⟨b,hb⟩ := exists_nat_ge (C * S.card / δ)
  let P := B ×ˢ B
  obtain ⟨⟨x,y⟩,hp,hm⟩ := P.exists_max_image (fun p => D.d p.1 p.2)
    ⟨(1,1),mem_product.mpr ⟨hone,hone⟩⟩
  let d := D.d x y
  let L := max (max Lmin (2*a)) (max (2*b+1) ((range n).sup fun i => (J i).L))
  let R := max Rmin (L + d + Q J n + a + d)
  let q := R + (L + d) + Q J n + d + a
  let s : Shape G := ⟨B,Λ,d,a,b,L,R,q,δ⟩
  let K := Function.update J n s
  have e (i : ℕ) (hi : i < n) : K i = J i := Function.update_of_ne hi.ne _ _
  have en : K n = s := Function.update_self _ _ _
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have lev (i : ℕ) (hi : i < n) : (J i).L ≤ L := by
    exact (le_sup (f := fun t => (J t).L) (mem_range.mpr hi)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K,e,?_,by rw [en],by rw [en],by rw [en],?_,?_,x,hx,y,hy,?_⟩
  · apply (hr.transfer e).succ
    · rw [en]; exact hone
    · rw [en]; exact hg
    · rw [en]; exact fun u hu v hv => hm (u,v) (mem_product.mpr ⟨hu,hv⟩)
    · rw [en]; exact hok.transfer e le_rfl
    · rw [en]; exact hδ
    · rw [en]; exact (div_le_iff₀' hδ).mp ha
    · rw [en]; exact (div_le_iff₀' hδ).mp hb
    · rw [en]; exact (le_max_right _ _).trans (le_max_left _ _)
    · rw [en]; exact (le_max_left _ _).trans (le_max_right _ _)
    · intro i hi; rw [en,e i hi]; exact lev i hi
    · rw [en,Q_eq e le_rfl]; exact le_max_right _ _
    · rw [width,en,Q_eq e le_rfl]; rfl
  · rw [en]; exact (le_max_left _ _).trans (le_max_left _ _)
  · rw [en]; exact le_max_left _ _
  · rw [en]

end Paper5.Reduction.Shapes
