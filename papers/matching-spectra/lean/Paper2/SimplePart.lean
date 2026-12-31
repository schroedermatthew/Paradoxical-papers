import Paper2.ConeForest
import Paper2.FiniteRefinement

/-! §10.1. The simple part of an ambient refinement cone at an idempotent.
This specializes the common lower bound and refinement argument of
Wehrung, Lemma 2.3, to the image of the peak. No cancellation is used. -/

namespace Paper2
namespace SimplePart

variable {M : Type} [AddCommMonoid M] {p x y z a b : M}

def Square (M : Type) [AddCommMonoid M] : Prop :=
  ∀ a b c d : M, a+b = c+d →
    ∃ w x y z : M, w+x = a ∧ y+z = b ∧ w+y = c ∧ x+z = d

def Roots (M : Type) [AddCommMonoid M] : Prop :=
  ∀ a : M, ∀ k : ℕ, 0 < k → ∀ x y : M, x+a = y+a →
    ∃ u : M, k • u = a ∧ x+u = y+u

def Full (p x : M) : Prop := Below x p ∧ ∃ n : ℕ, Below p (n • x)

theorem refl (x : M) : Below x x := ⟨0,add_zero _⟩

theorem left (x y : M) : Below x (x+y) := ⟨y,rfl⟩

theorem right (x y : M) : Below y (x+y) := ⟨x,add_comm _ _⟩

theorem plus (ha : Below x a) (hb : Below y b) : Below (x+y) (a+b) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  exact ⟨u+v,add_add_add_comm _ _ _ _⟩

theorem times (n : ℕ) (h : Below x y) : Below (n • x) (n • y) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨n • a,(smul_add _ _ _).symm⟩

theorem plus_bounded (he : p + p = p) (hx : Below x p) (hy : Below y p) :
    Below (x+y) p := by
  have := plus hx hy
  rwa [he] at this

theorem times_bounded (he : p + p = p) (hx : Below x p) (n : ℕ) :
    Below (n • x) p := by
  induction n with
  | zero => rw [zero_smul]; exact ⟨p,zero_add _⟩
  | succ n ih => rw [succ_nsmul]; exact plus_bounded he ih hx

theorem Full.grow (hx : Full p x) (hxy : Below x y) (hy : Below y p) : Full p y := by
  obtain ⟨n,hn⟩ := hx.2
  exact ⟨hy,n,hn.trans (times n hxy)⟩

theorem Full.shrink (hx : Full p x) (hy : Below y x)
    {n : ℕ} (hn : Below x (n • y)) : Full p y := by
  obtain ⟨k,hk⟩ := hx.2
  refine ⟨hy.trans hx.1,k*n,?_⟩
  rw [mul_smul]
  exact hk.trans (times k hn)

theorem Full.root (hx : Full p x) {n : ℕ} (hn : 0 < n) (he : n • y = x) : Full p y := by
  have h : Below y x := by
    rw [← he]
    cases n with
    | zero => omega
    | succ n => rw [succ_nsmul]; exact right _ _
  exact hx.shrink h (n := n) (he.symm ▸ refl x)

theorem split (hs : Square M) (h : Below x (y+z)) :
    ∃ a b, a+b = x ∧ Below a y ∧ Below b z := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨a,b,c,d,hx,_,hy,hz⟩ := hs _ _ _ _ hu
  exact ⟨a,b,hx,⟨c,hy⟩,⟨d,hz⟩⟩

/-- Take the union of the two fragments in a refinement of their
decompositions of y. It stays below their sum, even in a noncancellative cone. -/
theorem join (hs : Square M) (ha : Below a y) (hb : Below b y) :
    ∃ r, Below r (a+b) ∧ Below r y ∧ Below a r ∧ Below b r := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨w,x,z,t,hw,hz,hb',_⟩ := hs _ _ _ _ (hu.trans hv.symm)
  refine ⟨a+z,⟨w,?_⟩,⟨t,?_⟩,left _ _,⟨x,?_⟩⟩
  · rw [add_assoc,add_comm z w,hb']
  · rw [add_assoc,hz,hu]
  · rw [← hb',← hw]
    ac_rfl

/-- Shrink x into y while keeping the very same multiplicity bound. -/
theorem common_aux (hs : Square M) {n : ℕ} (h : Below x (n • y)) :
    ∃ r, Below r x ∧ Below r y ∧ Below x (n • r) := by
  induction n generalizing x with
  | zero =>
    rw [zero_smul] at h
    exact ⟨0,⟨x,zero_add _⟩,⟨y,zero_add _⟩,by rwa [zero_smul]⟩
  | succ n ih =>
    rw [succ_nsmul] at h
    obtain ⟨a,b,rfl,ha,hb⟩ := split hs h
    obtain ⟨c,hca,hcy,hac⟩ := ih ha
    obtain ⟨r,hr,hry,hcr,hbr⟩ := join hs hcy hb
    refine ⟨r,hr.trans (plus hca (refl _)),hry,?_⟩
    rw [succ_nsmul]
    exact plus (hac.trans (times n hcr)) hbr

theorem common (hs : Square M) (hx : Full p x) (hy : Full p y) :
    ∃ r, Full p r ∧ Below r x ∧ Below r y := by
  obtain ⟨n,hn⟩ := hy.2
  obtain ⟨r,hr,hr',h⟩ := common_aux hs (hx.1.trans hn)
  exact ⟨r,hx.shrink hr h,hr,hr'⟩

theorem halves (hr : Roots M) (ha : Full p a) (he : x+a = y+a) :
    ∃ u, Full p u ∧ u+u = a ∧ x+u = y+u := by
  obtain ⟨u,hu,h⟩ := hr a 2 (by decide) x y he
  exact ⟨u,ha.root (by decide : 0 < 2) hu,by rwa [two_smul] at hu,h⟩

/-- A symmetric two-by-two matrix of full entries with prescribed, possibly
different, row sums u and v. Its column sums are automatically u and v. -/
theorem padding (hs : Square M) (hr : Roots M) (hu : Full p x) (hv : Full p y) :
    ∃ j l k, Full p j ∧ Full p l ∧ Full p k ∧ j+l = x ∧ l+k = y := by
  obtain ⟨r,hr',⟨a,ha⟩,⟨b,hb⟩⟩ := common hs hu hv
  obtain ⟨l,hl,hll,_⟩ := halves hr hr' (x := 0) rfl
  have h₁ : a+l+l = x := by rw [add_assoc,hll,add_comm,ha]
  have h₂ : l+(l+b) = y := by rw [← add_assoc,hll,hb]
  have h₃ : Below (a+l) x := ⟨l,h₁⟩
  have h₄ : Below (l+b) y := ⟨l,(add_comm _ _).trans h₂⟩
  exact ⟨a+l,l,l+b,hl.grow (right _ _) (h₃.trans hu.1),hl,
    hl.grow (left _ _) (h₄.trans hv.1),h₁,h₂⟩

/-- Two applications of the root property retain the equality while
shrinking one common summand at a time. -/
theorem two_halves (hr : Roots M) {r c d : M} (h : Full p r)
    (e : (r+a)+(r+b) = (r+c)+(r+d)) :
    ∃ u v, Full p u ∧ Full p v ∧ u+u = r ∧ v+v = r ∧
      (u+a)+(v+b) = (u+c)+(v+d) := by
  have h₀ : (a+b+r)+r = (c+d+r)+r := by
    calc
      _ = (r+a)+(r+b) := by ac_rfl
      _ = (r+c)+(r+d) := e
      _ = _ := by ac_rfl
  obtain ⟨u,hu,hu',e₁⟩ := halves hr h h₀
  rw [add_right_comm (a+b),add_right_comm (c+d)] at e₁
  obtain ⟨v,hv,hv',e₂⟩ := halves hr h e₁
  refine ⟨u,v,hu,hv,hu',hv',?_⟩
  calc
    _ = a+b+u+v := by ac_rfl
    _ = c+d+u+v := e₂
    _ = _ := by ac_rfl

/-- The common summand supplies the full padding. Refine the residual
equality in the ambient monoid and add these matrices entry by entry. -/
theorem full_square (hs : Square M) (hr : Roots M) {c d : M}
    (ha : Full p a) (hb : Full p b) (hc : Full p c) (hd : Full p d) (he : a+b = c+d) :
    ∃ w x y z, Full p w ∧ Full p x ∧ Full p y ∧ Full p z ∧
      w+x = a ∧ y+z = b ∧ w+y = c ∧ x+z = d := by
  obtain ⟨r₀,h₀,h₀a,h₀b⟩ := common hs ha hb
  obtain ⟨r₁,h₁,h₁c,h₁d⟩ := common hs hc hd
  obtain ⟨r,h,hr₀,hr₁⟩ := common hs h₀ h₁
  obtain ⟨a',rfl⟩ := hr₀.trans h₀a
  obtain ⟨b',rfl⟩ := hr₀.trans h₀b
  obtain ⟨c',rfl⟩ := hr₁.trans h₁c
  obtain ⟨d',rfl⟩ := hr₁.trans h₁d
  obtain ⟨u,v,hu,hv,hru,hrv,e⟩ := two_halves hr h he
  obtain ⟨w,x,y,z,hw,hx,hy,hz⟩ := hs _ _ _ _ e
  obtain ⟨j,l,k,hj,hl,hk,hjl,hlk⟩ := padding hs hr hu hv
  have ea : (j+w)+(l+x) = r+a' := by
    rw [add_add_add_comm,hjl,hw,← add_assoc,hru]
  have eb : (l+y)+(k+z) = r+b' := by
    rw [add_add_add_comm,hlk,hx,← add_assoc,hrv]
  have ec : (j+w)+(l+y) = r+c' := by
    rw [add_add_add_comm,hjl,hy,← add_assoc,hru]
  have ed : (l+x)+(k+z) = r+d' := by
    rw [add_add_add_comm,hlk,hz,← add_assoc,hrv]
  have eap : Below ((j+w)+(l+x)) p := ea.symm ▸ ha.1
  have ebp : Below ((l+y)+(k+z)) p := eb.symm ▸ hb.1
  exact ⟨j+w,l+x,l+y,k+z,
    hj.grow (left _ _) ((left _ _).trans eap),
    hl.grow (left _ _) ((right _ _).trans eap),
    hl.grow (left _ _) ((left _ _).trans ebp),
    hk.grow (left _ _) ((right _ _).trans ebp),ea,eb,ec,ed⟩

/-- At an idempotent p the upper bound by a multiple of p is just
the upper bound by p itself. -/
def part (p : M) (he : p+p = p) : AddSubmonoid M where
  carrier := {x | x = 0 ∨ Full p x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl|ha) (rfl|hb)
    · exact Or.inl (zero_add _)
    · rw [zero_add]
      exact Or.inr hb
    · rw [add_zero]
      exact Or.inr ha
    · exact Or.inr (ha.grow (left a b) (plus_bounded he ha.1 hb.1))

variable (p) (he : p+p = p)

theorem conical (hc : ∀ x y : M, x+y = 0 → x = 0 ∧ y = 0)
    (a b : part p he) (h : a+b = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨ha,hb⟩ := hc a.val b.val (congrArg Subtype.val h)
  exact ⟨Subtype.ext ha,Subtype.ext hb⟩

theorem full_of_ne (a : part p he) (ha : a ≠ 0) : Full p a.val :=
  Or.resolve_left a.property (fun h => ha (Subtype.ext h))

theorem simple : SimpleCone (part p he) := by
  intro a ha b
  have h := full_of_ne p he a ha
  have hb : Below b.val p := by
    rcases b.property with h₀|h₁
    · rw [h₀]
      exact ⟨_,zero_add _⟩
    · exact h₁.1
  obtain ⟨n,hn⟩ := h.2
  obtain ⟨c,hc⟩ := hb.trans hn
  have hcp : Below c p :=
    (show Below c (n • a.val) from ⟨b.val,(add_comm _ _).trans hc⟩).trans
      (times_bounded he h.1 n)
  have hf := h.grow (right c a.val) (plus_bounded he hcp h.1)
  refine ⟨n+1,Nat.succ_pos _,⟨c+a.val,Or.inr hf⟩,Subtype.ext ?_⟩
  change b.val + (c+a.val) = (n+1) • a.val
  rw [← add_assoc,hc,succ_nsmul]

theorem divisible (hr : Roots M) : DivisibleCone (part p he) := by
  intro a n hn
  by_cases ha : a = 0
  · exact ⟨0,by simp [ha]⟩
  obtain ⟨u,hu,_⟩ := hr a.val n hn 0 0 rfl
  exact ⟨⟨u,Or.inr ((full_of_ne p he a ha).root hn hu)⟩,Subtype.ext hu⟩

theorem square (hs : Square M) (hr : Roots M) : Square (part p he) := by
  intro a b c d h
  by_cases ha : a = 0
  · refine ⟨0,0,c,d,by simp [ha],?_,zero_add _,zero_add _⟩
    simpa [ha] using h.symm
  by_cases hb : b = 0
  · refine ⟨c,d,0,0,?_,by simp [hb],add_zero _,add_zero _⟩
    simpa [hb] using h.symm
  by_cases hc : c = 0
  · refine ⟨0,a,0,b,zero_add _,zero_add _,by simp [hc],?_⟩
    simpa [hc] using h
  by_cases hd : d = 0
  · refine ⟨a,0,b,0,add_zero _,add_zero _,?_,by simp [hd]⟩
    simpa [hd] using h
  obtain ⟨w,x,y,z,hw,hx,hy,hz,e₁,e₂,e₃,e₄⟩ := full_square hs hr
    (full_of_ne p he a ha) (full_of_ne p he b hb) (full_of_ne p he c hc)
    (full_of_ne p he d hd) (congrArg Subtype.val h)
  exact ⟨⟨w,Or.inr hw⟩,⟨x,Or.inr hx⟩,⟨y,Or.inr hy⟩,⟨z,Or.inr hz⟩,
    Subtype.ext e₁,Subtype.ext e₂,Subtype.ext e₃,Subtype.ext e₄⟩

variable {t d : ℕ} [NeZero d]

theorem image_mem [NeZero t] (ι : BoxCone t d →+ M) (hp : p = ι BoxCone.peak)
    (x : BoxCone t d) : ι x ∈ part p he := by
  by_cases hx : x = 0
  · exact Or.inl (by simp [hx])
  · obtain ⟨n,_,y,hy⟩ := BoxCone.simple hx BoxCone.peak
    refine Or.inr ⟨⟨p,?_⟩,n,ι y,?_⟩
    · rw [hp,← map_add,BoxCone.add_peak]
    · rw [hp,← map_add,hy,map_nsmul]

end SimplePart
/-- §10.1. The simple part inherits countability from the ambient cone.
The root hypothesis is required only in the ambient monoid. -/
theorem simple_part {M : Type} [AddCommMonoid M] [Countable M] {t d : ℕ} [NeZero d]
    (ht : 2 ≤ t)
    (hc : ∀ a b : M, a+b = 0 → a = 0 ∧ b = 0)
    (hsq : ∀ a b c d : M, a+b = c+d →
      ∃ w x y z : M, w+x = a ∧ y+z = b ∧ w+y = c ∧ x+z = d)
    (hr : ∀ a : M, ∀ k : ℕ, 0 < k → ∀ x y : M, x+a = y+a →
      ∃ u : M, k • u = a ∧ x+u = y+u)
    (ι : BoxCone t d →+ M) (hi : Function.Injective ι) : ConeEmbedding t d := by
  have : NeZero t := ⟨by omega⟩
  let p := ι BoxCone.peak
  have he : p+p = p := by
    unfold p
    rw [← map_add,BoxCone.add_peak]
  let P := SimplePart.part p he
  have hp := SimplePart.conical p he hc
  let f : BoxCone t d →+ P := ι.codRestrict P (SimplePart.image_mem p he ι rfl)
  exact ⟨P,inferInstance,inferInstance,SimplePart.simple p he,SimplePart.divisible p he hr,
    refines_of_square hp (SimplePart.square p he hsq hr),hp,f,
    fun _ _ e => hi (congrArg Subtype.val e)⟩

end Paper2
