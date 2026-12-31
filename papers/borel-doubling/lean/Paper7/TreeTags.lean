import Paper7.TreeDivision

/-! # Paper 7, §8.3. Counting the starts and ends of clopen divisions

The first part is given one slice per input tag. On each of its k copies
we have a locally constant label. Outside that part the labels are ignored.
-/

noncomputable section
open Classical Function Set
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame.Division
variable {n m k : ℕ} (D : Fin m → Set (X n))
    (l : X n × (Fin m × Fin k) → Γ n × Fin m)

def send (p : X n × (Fin m × Fin k)) := ((l p).1 • p.1, (l p).2)
def domain (D : Fin m → Set (X n)) : Set (X n × (Fin m × Fin k)) := {p | p.1 ∈ D p.2.1}
abbrev Index := (Fin m × Fin k) × range l
def active (a : Index l) := D a.1.1 ∩ {x | l (x,a.1) = a.2.val}

variable (hd : ∀ i, IsClopen (D i)) (hl : IsLocallyConstant l)

include hd hl in
theorem closed (a : Index l) : IsClopen (active D l a) :=
  (hd _).inter ((hl.isClopen_fiber _).preimage (continuous_id.prodMk continuous_const))

def routes (hd : ∀ i, IsClopen (D i)) (hl : IsLocallyConstant l) : Routes n (Index l) where
  word a := path a.2.val.1
  src a := (active D l a).indicator fun _ => 1
  bit a x := by simp only [indicator]; split <;> omega
  borel a := ((closed D l hd hl a).continuous_indicator continuous_const).measurable

def slices (x : X n) := Finset.univ.filter (fun i => x ∈ D i)

variable [Fintype (range l)]

theorem departures (x : X n) :
    (routes D l hd hl).departures x = (k:ℤ) * (slices D x).card := by
  unfold Routes.departures
  rw [Fintype.sum_prod_type]
  have each (i : Fin m × Fin k) :
      (∑ t : range l, (routes D l hd hl).src (i,t) x) = if x ∈ D i.1 then 1 else 0 := by
    let b : range l := ⟨l (x,i),mem_range_self _⟩
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) ?_]
    · simp [routes,active,indicator,b]
    · intro a _ ha
      exact indicator_of_notMem (show x ∉ active D l (i,a) from fun h =>
        ha (Subtype.ext (Eq.symm h.2))) (fun _ => (1:ℤ))
  simp only [each]
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ _ : Fin k, if x ∈ D i then (1:ℤ) else 0) = _
  simp only [Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  simp only [Finset.sum_boole,slices]

def start (x : X n) (a : Index l) := (a.2.val.1⁻¹ • x,a.1)
def incoming (x : X n) := Finset.univ.filter (fun a : Index l => (start l x a).1 ∈ active D l a)

theorem arrivals (h : BijOn (send l) (domain (k := k) D) univ) (x : X n) :
    (routes D l hd hl).arrivals x = m := by
  let F := incoming D l x
  let tag := fun a : Index l => a.2.val.2
  have ok (a : Index l) (ha : a ∈ F) :
      start l x a ∈ domain D ∧ l (start l x a) = a.2.val ∧
        send l (start l x a) = (x,tag a) := by
    have e : (start l x a).1 ∈ active D l a := (Finset.mem_filter.mp ha).2
    have eq : l (start l x a) = a.2.val := e.2
    exact ⟨e.1,eq,by rw [send,eq]; simp [start,tag]⟩
  have inj : InjOn tag F := by
    intro a ha b hb eq
    obtain ⟨da,ea,sa⟩ := ok a ha
    obtain ⟨db,eb,sb⟩ := ok b hb
    have e := h.2.1 da db (sa.trans (by rw [eq,sb]))
    exact Prod.ext (congrArg Prod.snd e) (Subtype.ext (ea.symm.trans ((congrArg l e).trans eb)))
  have surj : F.image tag = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    obtain ⟨p,hp,he⟩ := h.2.2 (show (x,j) ∈ (univ : Set _) from trivial)
    let a : Index l := (p.2,⟨l p,mem_range_self _⟩)
    have hs : (start l x a).1 = p.1 :=
      (inv_smul_eq_iff.mpr (congrArg Prod.fst he).symm)
    refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
      congrArg Prod.snd he⟩
    rw [hs]
    exact ⟨hp,rfl⟩
  have cc := congrArg Finset.card surj
  rw [Finset.card_image_of_injOn inj,Finset.card_univ,Fintype.card_fin] at cc
  unfold Routes.arrivals
  simp only [routes,ends_at,path_end,indicator,Finset.sum_boole]
  exact_mod_cast cc

/-- k copies of a clopen part of mX cannot cover mX bijectively. -/
theorem no_clopen_division (hm : 1 ≤ m) (hn : m < n) (hk : m < k)
    (D : Fin m → Set (X n)) (hd : ∀ i, IsClopen (D i))
    (l : X n × (Fin m × Fin k) → Γ n × Fin m) (hl : IsLocallyConstant l)
    (h : BijOn (send l) (domain D) univ) : False := by
  let : NeZero n := ⟨by omega⟩
  let := hl.range_finite.fintype
  apply (routes D l hd hl).no_division hn hk
    (fun a => (closed D l hd hl a).continuous_indicator continuous_const)
    (fun x => (slices D x).card) (arrivals D l hd hl h) (departures D l hd hl)
  obtain ⟨p,hp,_⟩ := h.2.2 (show (Classical.arbitrary (X n),⟨0,hm⟩) ∈ (univ : Set (X n × Fin m))
    from trivial)
  exact ⟨p.1,Finset.card_pos.mpr ⟨p.2.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩⟩

end Paper7.TreeGame.Division
