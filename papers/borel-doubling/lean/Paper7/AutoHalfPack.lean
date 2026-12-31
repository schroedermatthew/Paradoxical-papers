import Paper7.AutoDouble

/-!
# Paper 7, §4.4. Adding copies and grouping them in pairs

Composition retains a finite label set. The reindexing of the copies uses
one transposition for each pair of input and output labels.
-/

open Function Set

namespace Paper7.Auto
open Pairing Paper7.Ordering

variable {G X : Type} [Group G] [MulAction G X] {i j k : ℕ}

section
variable [MeasurableSpace X] [Countable G]

/-- Extend a Borel packing by the identity on one extra copy. -/
theorem pack_add (h : Packs G X i j) : Packs G X (i+1) (j+1) := by
  obtain ⟨l,hf,hm,hi⟩ := h
  let next : G × Fin j → G × Fin (j+1) := fun u => (u.1,u.2.succ)
  refine ⟨ClopenEquiv.add l,?_,?_,?_⟩
  · apply ((hf.image next).insert (1,0)).subset
    rintro _ ⟨⟨x,a⟩,rfl⟩
    induction a using Fin.cases with
    | zero => exact Or.inl rfl
    | succ a => exact Or.inr ⟨_,mem_range_self (f := l) (x,a),rfl⟩
  · intro y
    have e : {p | ClopenEquiv.add l p = y} =
        ⋃ a : Fin (i+1), {p : X × Fin (i+1) | p.2 = a} ∩
          {p | ClopenEquiv.add l (p.1,a) = y} := by ext; simp
    rw [e]
    apply MeasurableSet.iUnion
    intro a
    apply MeasurableSet.inter (measurable_snd (MeasurableSet.singleton a))
    induction a using Fin.cases with
    | zero =>
      by_cases hy : (1,0) = y <;> simp [ClopenEquiv.add,hy]
    | succ a =>
      have hb : BorelChoice (fun p : X × Fin (i+1) => l (p.1,a)) :=
        fun b => (measurable_fst.prodMk measurable_const) (hm b)
      exact hb.comp next y
  · rintro ⟨x,a⟩ ⟨y,b⟩ e
    induction a using Fin.cases <;> induction b using Fin.cases <;>
      simp [dispatch,ClopenEquiv.add] at e ⊢
    · exact e
    · exact (Fin.succ_ne_zero _ e.2.symm).elim
    · rename_i a b
      exact Prod.mk.inj (hi (a₁ := (x,a)) (a₂ := (y,b)) (Prod.ext e.1 e.2))

theorem pack_compose (hg : ∀ g : G, Measurable (fun x : X => g • x))
    (h : Packs G X i j) (h' : Packs G X j k) : Packs G X i k := by
  obtain ⟨l,hf,hl,hi⟩ := h
  obtain ⟨m,hf',hm,hi'⟩ := h'
  have bl : BorelChoice l := hl
  have hd : Measurable (dispatch l) :=
    measurable_switch bl (fun t p => (t.1 • p.1,t.2))
      (fun t => ((hg t.1).comp measurable_fst).prodMk measurable_const)
  have bm : BorelChoice (m ∘ dispatch l) := fun t => hd (hm t)
  let combine : (G × Fin j) × (G × Fin k) → G × Fin k := fun z => (z.2.1 * z.1.1,z.2.2)
  let f : Code G X i k := fun p => combine (l p,m (dispatch l p))
  refine ⟨f,?_,(bl.prod bm).comp combine,?_⟩
  · apply ((hf.prod hf').image combine).subset
    rintro _ ⟨p,rfl⟩
    exact ⟨_,⟨mem_range_self p,mem_range_self (dispatch l p)⟩,rfl⟩
  · have he : dispatch f = dispatch m ∘ dispatch l := by
      funext p
      simp [dispatch,f,combine,mul_smul]
    rw [he]
    exact hi'.comp hi

/-- Dropping one input copy leaves an omission in every orbit of the
amplified action. We retain the other input labels by a transposition. -/
theorem copies_compression {n : ℕ} (h : Packs G X (n+1) n) :
    FiniteCompression (G × Equiv.Perm (Fin n)) (X × Fin n) := by
  obtain ⟨l,hf,hm,hi⟩ := h
  let incl : X × Fin n → X × Fin (n+1) := fun p => (p.1,p.2.succ)
  have h_incl : Measurable incl :=
    measurable_fst.prodMk ((measurable_of_finite Fin.succ).comp measurable_snd)
  let permute : (G × Fin n) × Fin n → G × Equiv.Perm (Fin n) :=
    fun z => (z.1.1,Equiv.swap z.2 z.1.2)
  let w : X × Fin n → G × Equiv.Perm (Fin n) := fun p => permute (l (incl p),p.2)
  have bl : BorelChoice (l ∘ incl) := fun t => h_incl (hm t)
  have bp : BorelChoice (Prod.snd : X × Fin n → Fin n) :=
    fun t => measurable_snd (MeasurableSet.singleton t)
  refine ⟨w,?_,(bl.prod bp).comp permute,?_⟩
  · apply ((hf.prod (finite_univ (α := Fin n))).image permute).subset
    rintro _ ⟨p,rfl⟩
    exact ⟨(l (incl p),p.2),⟨mem_range_self _,mem_univ _⟩,rfl⟩
  · have d : (fun p => w p • p) = dispatch l ∘ incl := by
      funext p
      exact Prod.ext rfl (Equiv.swap_apply_left _ _)
    rw [d]
    constructor
    · apply hi.comp
      intro a b e
      have hx := congrArg Prod.fst e
      have hy := congrArg Prod.snd e
      exact Prod.ext hx (Fin.succ_injective _ hy)
    · rintro ⟨x,i⟩
      let v := l (x,0)
      refine ⟨(v.1,Equiv.swap i v.2),?_⟩
      rintro ⟨p,hp⟩
      have he : incl p = (x,0) := hi (hp.trans (Prod.ext rfl (Equiv.swap_apply_left _ _)))
      exact Fin.succ_ne_zero _ (congrArg Prod.snd he)

end

def flatten (p : (X × Fin 2) × Fin i) : X × Fin (2*i) :=
  (p.1.1,finProdFinEquiv (p.1.2,p.2))

theorem flatten_inj : Injective (flatten (X := X) (i := i)) := by
  intro p q he
  have h := finProdFinEquiv.injective (congrArg Prod.snd he :
    finProdFinEquiv (p.1.2,p.2) = finProdFinEquiv (q.1.2,q.2))
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.fst h
  have hz := congrArg Prod.snd h
  exact Prod.ext (Prod.ext hx hy) hz

theorem measurable_flatten [MeasurableSpace X] : Measurable (flatten (X := X) (i := i)) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_of_finite finProdFinEquiv).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

def regroup (u : (G × Fin (2*j)) × Fin 2) : (G × Equiv.Perm (Fin 2)) × Fin j :=
  let v : Fin 2 × Fin j := finProdFinEquiv.symm u.1.2
  ((u.1.1,Equiv.swap u.2 v.1),v.2)

/-- Change labels separately on each piece. The target orbit action is the
action on two copies, while the outer tags now range over half as many copies. -/
theorem pack_pairs [MeasurableSpace X] [Countable G] (h : Packs G X (2*i) (2*j)) :
    Packs (G × Equiv.Perm (Fin 2)) (X × Fin 2) i j := by
  obtain ⟨l,hf,hl,hi⟩ := h
  let f : Code (G × Equiv.Perm (Fin 2)) (X × Fin 2) i j :=
    fun p => regroup (l (flatten p),p.1.2)
  have bl : BorelChoice (l ∘ flatten (i := i)) := fun t => measurable_flatten (hl t)
  have bp : BorelChoice (fun p : (X × Fin 2) × Fin i => p.1.2) :=
    fun t => (measurable_snd.comp measurable_fst) (MeasurableSet.singleton t)
  refine ⟨f,?_,(bl.prod bp).comp regroup,?_⟩
  · apply ((hf.prod (finite_univ (α := Fin 2))).image (regroup (j := j))).subset
    rintro _ ⟨p,rfl⟩
    exact ⟨(l (flatten p),p.1.2),⟨mem_range_self _,mem_univ _⟩,rfl⟩
  · have he : flatten ∘ dispatch f = dispatch l ∘ flatten (i := i) := by
      funext p
      let u := l (flatten p)
      let v : Fin 2 × Fin j := finProdFinEquiv.symm u.2
      change (u.1 • p.1.1,finProdFinEquiv (Equiv.swap p.1.2 v.1 p.1.2,v.2)) =
        (u.1 • p.1.1,u.2)
      rw [Equiv.swap_apply_left,Prod.mk.eta]
      exact Prod.ext rfl (finProdFinEquiv.apply_symm_apply _)
    have hinj : Injective (flatten ∘ dispatch f) := he.symm ▸ hi.comp flatten_inj
    exact hinj.of_comp

end Paper7.Auto
