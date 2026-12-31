import Paper9.CutRoute

/-! §2.2. Lemma 1, including both packing constants. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} [ContinuousConstSMul G X]

variable (p : Packing G A B (Fin (n+1)) (Fin n)) {r : X → G} {T : Finset G}
    {k : X → Plan G n} (lc : IsLocallyConstant r) (hr : ∀ x, r x ∈ T)
    (lk : IsLocallyConstant k)
    (ok : ∀ x ∈ B, Works (labels B T r (owner r x)) (slots p T r (owner r x)) (k (owner r x)))

omit [ContinuousConstSMul G X] in
lemma mask_short {S : Set G} {d : ℕ} (h : IsClopen A)
    (p : Packing G A B (Fin m) (Fin n)) (b : ∀ i x, x ∈ A → Words S d (p.step i x).1) :
    Short G S d A B m n := by
  let f (i) (x : X) := (if x ∈ A then (p.step i x).1 else 1,(p.step i x).2)
  refine ⟨⟨f,fun i => (test h).comp₂ (p.lc i)
    (fun q t => (if q then t.1 else 1,t.2)),?_,?_⟩,?_⟩
  · intro i x hx
    simpa [f,hx] using p.into i x hx
  · intro i j x y hx hy e eq
    apply p.inj _ _ _ _ hx hy e
    simpa [f,hx,hy] using eq
  intro i x
  change Words S d (f i x).1
  by_cases hx : x ∈ A
  · simpa [f,hx] using b i x hx
  simp only [f,hx,ite_false]
  exact Words.one _

variable {S : Set G} (bound : ∀ y, Words S (4*n) (r y))
    (hp : ∀ i x, Words S 1 (p.step i x).1)

include lc hr lk ok bound in
lemma send_pool (hb : IsClopen B) : Short G S (8*n) B (reserved B r k) 1 (Width n) := by
  let a (x : X) := (k (owner r x)).send (r x)
  have l : IsLocallyConstant a := (lk.comp_continuous (move lc)).comp₂ lc (fun b g => b.send g)
  have v (x : X) (h : x ∈ B) : (a x).1 ∈ (k (owner r x)).pool :=
    ((ok x h).2.2.2.1 (label_mem T r x h hr)).1
  have d (x : X) (h : x ∈ B) : (a x).1 ∈ labels B T r (owner r x) :=
    (ok x h).1 (v _ h)
  refine mask_short hb ⟨fun _ x => send r x (a x),
    fun _ => lc.comp₂ l (fun g t => (t.1⁻¹*g,t.2)),?_,?_⟩ ?_
  · intro i x hx
    obtain ⟨h,e,f⟩ := unpack (d x hx)
    exact ⟨h,by rw [e,f]; exact v _ hx⟩
  · intro i j x y hx hy e f
    obtain ⟨u,b⟩ := recover (d x hx) (d y hy) e f
    have hi : r x ∈ labels B T r (owner r x) := label_mem T r x hx hr
    unfold a at b
    rw [u] at b hi
    have w := (ok y hy).2.2.2.2 hi (label_mem T r y hy hr) b
    unfold owner at u
    rw [w] at u
    exact ⟨Subsingleton.elim _ _,smul_left_cancel _ u⟩
  intro i x hx
  have t := bound ((send r x (a x)).1 • x)
  rw [(unpack (d x hx)).2.1] at t
  exact (t.inv.mul (bound x)).mono (by omega)

include lc hr lk ok bound hp in
lemma repack (ha : IsClopen A) : Short G S (8*n+1) A (B \ reserved B r k) (n+1) (n+1) := by
  let y (i) (x : X) := (p.step i x).1 • x
  let slot (i) (x : X) := (r (y i x),(p.step i x).2.castSucc)
  let a (i) (x : X) := (k (owner r (y i x))).pack (slot i x)
  have l (i) : IsLocallyConstant (a i) := by
    have c : Continuous (y i) := move ((p.lc i).comp Prod.fst)
    exact ((lk.comp_continuous (move lc)).comp_continuous c).comp₂
      ((lc.comp_continuous c).comp₂ (p.lc i) (fun g t => (g,t.2.castSucc))) (fun b t => b.pack t)
  have hi (i x) (h : x ∈ A) : slot i x ∈ slots p T r (owner r (y i x)) :=
    used_mem p T r _ (p.into _ _ h) hr _ ⟨i,x,h,rfl,rfl⟩
  have d (i x) (h : x ∈ A) :
      (a i x).1 ∈ labels B T r (owner r (y i x)) ∧
        (a i x).1 ∉ (k (owner r (y i x))).pool :=
    Finset.mem_sdiff.mp ((ok _ (p.into i x h)).2.1 (hi _ _ h)).1
  let w (i x) := send r (y i x) (a i x)
  refine mask_short ha ⟨fun i x => ((w i x).1 * (p.step i x).1,(w i x).2),?_,?_,?_⟩ ?_
  · intro i
    have c : Continuous (y i) := move ((p.lc i).comp Prod.fst)
    exact ((lc.comp_continuous c).comp₂ (l i) (fun g t => (t.1⁻¹*g,t.2))).comp₂
      (p.lc i) (fun t s => (t.1*s.1,t.2))
  · intro i x hx
    dsimp only
    rw [mul_smul]
    obtain ⟨h,e,f⟩ := unpack (d i x hx).1
    exact ⟨h,fun u => (d i x hx).2 (by rw [← e,← f]; exact u.2)⟩
  · intro i j x z hx hz e f
    dsimp only at f
    rw [mul_smul,mul_smul] at f
    obtain ⟨u,b⟩ := recover (d i x hx).1 (d j z hz).1 e f
    have hh := hi i x hx
    unfold a at b
    rw [u] at b hh
    have w' := (ok _ (p.into j z hz)).2.2.1 hh (hi j z hz) b
    have eq : r (y i x) = r (y j z) := congrArg Prod.fst w'
    unfold owner at u
    rw [eq] at u
    exact p.inj i j x z hx hz (Fin.castSucc_inj.mp
      (congrArg (fun t : G × Fin (n+1) => t.2) w')) (smul_left_cancel _ u)
  intro i x hx
  have t := bound ((send r (y i x) (a i x)).1 • y i x)
  rw [(unpack (d i x hx).1).2.1] at t
  exact ((t.inv.mul (bound (y i x))).mul (hp i x)).mono (by omega)

theorem short_reserve [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    (ha : IsClopen A) (hb : IsClopen B) (h : Short G S 1 A B (n+1) n) :
    ∃ R ⊆ B, IsClopen R ∧ Short G S (8*n+1) A (B \ R) (n+1) (n+1) ∧
      Short G S (8*n) B R 1 (Width n) := by
  obtain ⟨q,b⟩ := h
  obtain ⟨r,l,d,f⟩ := assignment q b ha hb
  have t (x : X) : r x ∈ l.range_finite.toFinset := l.range_finite.mem_toFinset.mpr (mem_range_self x)
  obtain ⟨k,hk,o⟩ := choose_plans ha hb q l t f
  refine ⟨reserved B r k,fun _ h => h.1,?_,repack q l t hk o d b ha,send_pool q l t hk o d hb⟩
  exact closed_test ((test hb).comp₂
    (l.comp₂ (hk.comp_continuous (move l)) (fun g b => g ∈ b.pool)) And)

theorem lemma1 [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    (ha : IsClopen A) (hb : IsClopen B) (h : Fits G A B (n+1) n) :
    ∃ R ⊆ B, IsClopen R ∧ Fits G A (B \ R) (n+1) (n+1) ∧ Fits G B R 1 (2*(n+1)-1) := by
  obtain ⟨q⟩ := h
  obtain ⟨R,r,c,⟨v,_⟩,⟨w,_⟩⟩ := short_reserve (G := G) (n := n) (S := univ)
    ha hb ⟨q,fun _ _ => Words.letter (mem_univ _)⟩
  exact ⟨R,r,c,⟨v⟩,⟨w⟩⟩

end Paper9.Cut
