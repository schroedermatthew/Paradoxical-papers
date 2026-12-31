import Paper5.TwoForestsCharge
import Paper5.TwoForestsPacking

/-! # A family of injective directed forests (§8.1) -/

noncomputable section
namespace Paper5.Arrows

open Classical Filter Topology TopologicalSpace

/-- Vertices are group elements with a layer label. -/
structure Site (Γ L : Type) where
  pos : Γ
  layer : L

variable {Γ X L C : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]

instance [Countable Γ] [Countable L] : Countable (Site Γ L) :=
  Function.Injective.countable (f := fun v : Site Γ L => (v.pos,v.layer))
    (by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h)

instance : MulAction Γ (Site Γ L) where
  smul g v := ⟨g * v.pos,v.layer⟩
  one_smul v := by change Site.mk (1 * v.pos) v.layer = v; rw [one_mul]
  mul_smul g h v := by
    change Site.mk ((g*h) * v.pos) v.layer = Site.mk (g * (h * v.pos)) v.layer
    rw [mul_assoc]

abbrev Levels (n : ℕ) := Fin n ⊕ Fin (n+1)

def side {n : ℕ} : Levels n → Bool := Sum.elim (fun _ => false) (fun _ => true)

variable {n : ℕ}

def join (A : Packing Γ X (Fin n × Bool × C) (Fin n))
    (B : Packing Γ X (Fin (n+1) × Bool × C) (Fin (n+1))) :
    Packing Γ X (Levels n × Bool × C) (Levels n) where
  step i x := match i.1 with
    | .inl j => Prod.map id Sum.inl (A.step (j,i.2) x)
    | .inr j => Prod.map id Sum.inr (B.step (j,i.2) x)
  lc i := by
    rcases i with ⟨a | b,t⟩
    · exact (A.lc (a,t)).comp (Prod.map id Sum.inl)
    · exact (B.lc (b,t)).comp (Prod.map id Sum.inr)
  inj := by
    rintro ⟨a | b,t⟩ ⟨a' | b',s⟩ x y h e
    · obtain ⟨eq,hxy⟩ := A.inj (a,t) (a',s) x y (Sum.inl.inj h) e
      exact ⟨congrArg (Prod.map Sum.inl id) eq,hxy⟩
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · obtain ⟨eq,hxy⟩ := B.inj (b,t) (b',s) x y (Sum.inr.inj h) e
      exact ⟨congrArg (Prod.map Sum.inr id) eq,hxy⟩

variable [ContinuousConstSMul Γ X]

/-- At a vertex with position γ, consult the packing at γ⁻¹x and
multiply γ on the right by the inverse of the selected motion. -/
def Packing.arrows (A : Packing Γ X (L × Bool × C) L) : Net Γ X (Site Γ L) C where
  edge x v b c :=
    let p := A.step (v.layer,b,c) (v.pos⁻¹ • x)
    ⟨v.pos * p.1⁻¹,p.2⟩
  lc v b c := ((A.lc (v.layer,b,c)).comp_continuous (continuous_const_smul v.pos⁻¹)).comp
    fun p => Site.mk (v.pos * p.1⁻¹) p.2
  eqv g x v b c := by
    change Site.mk ((g * v.pos) * (A.step (v.layer,b,c) ((g * v.pos)⁻¹ • (g • x))).1⁻¹)
      (A.step (v.layer,b,c) ((g * v.pos)⁻¹ • (g • x))).2 = _
    simp only [mul_inv_rev, mul_smul, inv_smul_smul,mul_assoc]
    rfl
  inj x := by
    rintro ⟨p,l⟩ ⟨q,m⟩ b b' c c' e
    let s := A.step (l,b,c) (p⁻¹ • x)
    let t := A.step (m,b',c') (q⁻¹ • x)
    change Site.mk (p * s.1⁻¹) s.2 = Site.mk (q * t.1⁻¹) t.2 at e
    obtain ⟨ep,el⟩ := Site.mk.inj e
    have act := congrArg (fun g : Γ => g⁻¹ • x) ep
    simp only [mul_inv_rev,inv_inv,mul_smul] at act
    obtain ⟨ei,ex⟩ := A.inj (l,b,c) (m,b',c') (p⁻¹ • x) (q⁻¹ • x) el act
    have et : s = t := by dsimp only [s,t]; rw [ei,ex]
    rw [et] at ep
    have eq := mul_right_cancel ep
    simp only [Prod.mk.injEq] at ei
    exact ⟨by rw [eq,ei.1],ei.2⟩

def Respects (D : Net Γ X (Site Γ (Levels n)) C) : Prop :=
  ∀ x v b c, side (D.edge x v b c).layer = side v.layer

omit [ContinuousConstSMul Γ X] in
/-- Every nonempty finite vertex set has a vertex with no outgoing
arrow into that set. Since at most one arrow ends there it is a leaf
or an isolated vertex in the induced undirected graph. -/
theorem Net.leaf (D : Net Γ X (Site Γ L) C) (z : D.Choices)
    (s : Finset (Site Γ L)) (hs : s.Nonempty) :
    ∃ v ∈ s, ∀ c, D.edge z.val.1 v (z.val.2 v) c ∉ s := by
  by_contra! bad
  exact z.property s hs bad

theorem pair (h : ∀ l : ℕ, n ≤ l → ∀ a : ℕ, Fits Γ X a l) (C : Type) [Fintype C] :
    ∃ D : Net Γ X (Site Γ (Levels n)) C, Respects D := by
  obtain ⟨A⟩ := packing_of_fits (I := Fin n × Bool × C) (h n le_rfl _)
  obtain ⟨B⟩ := packing_of_fits (I := Fin (n+1) × Bool × C) (h _ (Nat.le_succ n) _)
  refine ⟨(join A B).arrows, ?_⟩
  rintro x ⟨g,i | i⟩ b c <;> rfl

end Paper5.Arrows
