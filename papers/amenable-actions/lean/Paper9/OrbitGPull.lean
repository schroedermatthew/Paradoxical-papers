import Paper9.OrbitGControl
import Paper9.OrbitGSelect

/-! Lemma 30(b). The projected finite relation only enters
through the properties of its full inverse image. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.OrbitG

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {D N : Subgroup G} {R F : X → X → Prop}

variable {D₀ N₀ : Subgroup G} {s : X → X}

def Orb (N : Subgroup G) (x y : X) := ∃ u ∈ N, u • x = y
def NormalIn (D N : Subgroup G) : Prop :=
  N ≤ D ∧ ∀ k ∈ D, ∀ a ∈ N, k * a * k⁻¹ ∈ N

omit [TopologicalSpace X] in
theorem Orb.eqv (N : Subgroup G) : Equivalence (Orb N (X := X)) := by
  refine ⟨fun x => ⟨1,N.one_mem,one_smul _ x⟩,?_,?_⟩
  · rintro x _ ⟨g,h,rfl⟩
    exact ⟨g⁻¹,N.inv_mem h,inv_smul_smul _ _⟩
  · rintro x _ _ ⟨g,h,rfl⟩ ⟨l,k,rfl⟩
    exact ⟨l*g,N.mul_mem k h,mul_smul _ _ _⟩

omit [TopologicalSpace X] in
theorem NormalIn.conj (hn : NormalIn D N) {g} (h : g ∈ D) {x y : X}
    (r : Orb N x y) : Orb N (g • x) (g • y) := by
  obtain ⟨a,ha,rfl⟩ := r
  exact ⟨_,hn.2 g h a ha,by simp [mul_smul]⟩

def pull (s : X → X) (F : X → X → Prop) (x y : X) := F (s x) (s y)

theorem pull_bound (c : Control D₀ N₀ R) (p : Control D N F) (le : D₀ ≤ D)
    (sel : Selector R s) : ∃ J : Finset G, (∀ g ∈ J, g ∈ D) ∧
    ∀ x y, pull s F x y → ∃ g ∈ J, g • x = y := by
  classical
  obtain ⟨A,ad,a⟩ := c.bound
  obtain ⟨B,bd,b⟩ := p.bound
  let L := (↑A : Set G) ×ˢ ((↑B : Set G) ×ˢ (↑A : Set G))
  have lf : L.Finite := A.finite_toSet.prod (B.finite_toSet.prod A.finite_toSet)
  let f (w : G × G × G) := w.1⁻¹ * w.2.1 * w.2.2
  refine ⟨(lf.image f).toFinset,?_,?_⟩
  · intro g hg
    obtain ⟨⟨j,k,l⟩,⟨hj,hk,hl⟩,rfl⟩ := (lf.image f).mem_toFinset.mp hg
    exact D.mul_mem (D.mul_mem (D.inv_mem (le (ad _ hj))) (bd _ hk)) (le (ad _ hl))
  · intro x y h
    obtain ⟨g,hg,eg⟩ := a x _ (sel.inside x)
    obtain ⟨j,hj,ej⟩ := a y _ (sel.inside y)
    obtain ⟨k,hk,ek⟩ := b _ _ h
    refine ⟨f (j,k,g),(lf.image f).mem_toFinset.mpr ⟨(j,k,g),⟨hj,hk,hg⟩,rfl⟩,?_⟩
    simp [f,mul_smul,eg,ek,← ej]

variable [ContinuousConstSMul G X]

theorem near_select (c : Control D₀ N₀ R) (le : D₀ ≤ D) (ln : N₀ ≤ N)
    (sel : Selector R s) (x) :
    ∃ k ∈ D, k • x = s x ∧ ∀ᶠ z in 𝓝 x, Orb N (k • z) (s z) := by
  obtain ⟨k,hk,e,ev⟩ := c.loc _ _ (sel.inside x)
  obtain ⟨U,hU,near⟩ := c.near (s x)
  have h : U ∈ 𝓝 (k • x) := by rwa [e]
  refine ⟨k,le hk,e,?_⟩
  filter_upwards [ev,(continuous_const_smul k).continuousAt h,sel.cont.continuousAt hU]
    with z hz u v
  obtain ⟨a,ha,m⟩ := near _ u _ v (c.eqv.trans (c.eqv.symm hz) (sel.inside z))
  exact ⟨a,ln ha,m⟩

theorem lemma30b (c : Control D₀ N₀ R) (p : Control D N F) (le : D₀ ≤ D)
    (ln : N₀ ≤ N) (hn : NormalIn D N) (nf : ∀ x y, Orb N x y → F x y)
    (sel : Selector R s) : Control D N (pull s F) ∧ R ≤ pull s F := by
  have ns := near_select c le ln sel
  refine ⟨⟨⟨fun _ => p.eqv.refl _,fun r => p.eqv.symm r,fun r u => p.eqv.trans r u⟩,
    p.closed.preimage ((sel.cont.comp continuous_fst).prodMk (sel.cont.comp continuous_snd)),
    pull_bound c p le sel,?_,?_,?_⟩,?_⟩
  · intro x y r
    obtain ⟨j,hj,ej,uj⟩ := ns x
    obtain ⟨k,hk,ek,uk⟩ := ns y
    obtain ⟨d,hd,ed,ud⟩ := p.loc _ _ r
    let g := k⁻¹ * d * j
    have eq : g • x = y := by simp [g,mul_smul,ej,ed,← ek]
    rw [← ej] at ud
    have ev : ∀ᶠ z in 𝓝 (g • x), Orb N (k • z) (s z) := by rwa [eq]
    refine ⟨g,D.mul_mem (D.mul_mem (D.inv_mem hk) hd) hj,eq,?_⟩
    filter_upwards [uj,(continuous_const_smul g).continuousAt.eventually ev,
      (continuous_const_smul j).continuousAt.eventually ud] with z u v h
    have he : k • g • z = d • j • z := by simp [g,mul_smul]
    rw [he] at v
    exact p.eqv.trans (p.eqv.symm (nf _ _ u)) (p.eqv.trans h (nf _ _ v))
  · intro x
    obtain ⟨k,hk,_,ev⟩ := ns x
    obtain ⟨U,hU,n⟩ := p.near (s x)
    let V := {z | Orb N (k • z) (s z)} ∩ (s ⁻¹' U)
    refine ⟨V,inter_mem ev (sel.cont.continuousAt hU),?_⟩
    intro z hz w hw r
    have orb := Orb.eqv (X := X) N
    have e := orb.trans hz.1 (orb.trans (n _ hz.2 _ hw.2 r) (orb.symm hw.1))
    simpa [Orb] using hn.conj (D.inv_mem hk) e
  · intro u hu x e
    obtain ⟨k,hk,_,ev⟩ := ns x
    have ev' : ∀ᶠ z in 𝓝 (u • x), Orb N (k • z) (s z) := by rwa [e]
    filter_upwards [ev,(continuous_const_smul u).continuousAt.eventually ev'] with z hz h
    have orb := Orb.eqv (X := X) N
    exact nf _ _ (orb.trans (orb.symm hz) (orb.trans (hn.conj hk ⟨u,hu,rfl⟩) h))
  · intro x y r
    unfold pull
    rw [sel.same r]
    exact p.eqv.refl _

end Paper9.OrbitG
