import Paper9.AFExchange

/-! §4.3. Start with a clopen transversal and partition its complement
into finitely many clopen partial transversals. Exchanging each of
these with the part of the base that it meets gives the level maps. -/

open Set TopologicalSpace
namespace Paper9.AF
variable {X : Type} [TopologicalSpace X] {R : X → X → Prop}

def pattern {I : Type} (C : I → Set X) (x : X) : Set I := {i | x ∈ C i}

lemma pattern_cl {I : Type} [Finite I] {C : I → Set X} (h : ∀ i, IsClopen (C i))
    (a : Set I) : IsClopen {x | pattern C x = a} := by
  classical
  let V (i : I) := if i ∈ a then C i else (C i)ᶜ
  have c (i) : IsClopen (V i) := by
    unfold V
    split
    · exact h _
    exact (h _).compl
  have e : {x | pattern C x = a} = ⋂ i, V i := by
    ext x
    rw [mem_ofPred_eq,mem_iInter]
    constructor
    · intro k i
      have iff : x ∈ C i ↔ i ∈ a := Set.ext_iff.mp k i
      by_cases hi : i ∈ a <;> simp [V,hi,iff]
    · intro k
      ext i
      change x ∈ C i ↔ i ∈ a
      by_cases hi : i ∈ a
      · exact iff_of_true (by simpa only [V,ite_eq_left hi] using k i) hi
      exact iff_of_false (by simpa only [V,ite_eq_right hi,Set.mem_compl_iff] using k i) hi
  rw [e]
  exact ⟨isClosed_iInter fun i => (c i).1,isOpen_iInter_of_finite fun i => (c i).2⟩

/-- One distinguished sheet meets every class. The remaining
sheets can miss classes, but each meets a class at most once. -/
structure Sheets (R : X → X → Prop) where
  I : Type
  finite : Finite I
  C : I → Set X
  cl : ∀ i, IsClopen (C i)
  thin : ∀ i, Thin R (C i)
  cover : ∀ x, ∃ i, x ∈ C i
  unique : ∀ {i j x}, x ∈ C i → x ∈ C j → i = j
  root : I
  mark : Mark R (C root)

variable [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X]

theorem sheets (t : AFTower R) : Nonempty (Sheets R) := by
  obtain ⟨M,b,_⟩ := select t isClopen_univ (fun x => sat_self t (mem_univ x))
  obtain ⟨D,d,cov⟩ := cover t
  let U (i : D) := i.val
  let C : Option (Set D) → Set X
    | none => M
    | some a => Mᶜ ∩ {x | pattern U x = a}
  refine ⟨⟨_,inferInstance,C,?_,?_,?_,?_,none,b⟩⟩
  · rintro (_|a)
    · exact b.cl
    exact b.cl.compl.inter (pattern_cl (C := U) (fun i => (d _ i.property).1) a)
  · rintro (_|a)
    · exact b.thin
    intro x hx y hy e
    obtain ⟨V,v,h⟩ := cov x
    have k : pattern U x = pattern U y := hx.2.trans hy.2.symm
    have h' : (⟨V,v⟩ : D) ∈ pattern U y := k ▸ (show (⟨V,v⟩ : D) ∈ pattern U x from h)
    exact (d V v).2 h h' e
  · intro x
    by_cases h : x ∈ M
    · exact ⟨none,h⟩
    exact ⟨some (pattern U x),h,rfl⟩
  · rintro (_|a) (_|a') x hx hy
    · rfl
    · exact (hy.1 hx).elim
    · exact (hx.1 hy).elim
    exact congrArg some (hx.2.symm.trans hy.2)

omit [ZeroDimensionalSpace X] in
lemma Sheets.moves (s : Sheets R) (t : AFTower R) (i : s.I) :
    ∃ f : X ≃ₜ X, (i = s.root → f = Homeomorph.refl X) ∧ (∀ x, R x (f x)) ∧
      ∀ x ∈ s.C s.root, x ∈ sat R (s.C i) → f x ∈ s.C i := by
  by_cases h : i = s.root
  · subst i
    exact ⟨Homeomorph.refl X,fun _ => rfl,t.equiv.refl,fun _ hx _ => hx⟩
  have d : Disjoint (s.C s.root) (s.C i) :=
    disjoint_left.mpr fun _ a b => h (s.unique b a)
  obtain ⟨f,m,_,_,go,_⟩ := exchange t s.mark (s.cl i) (s.thin i) d
  exact ⟨f,fun e => (h e).elim,m,go⟩

end Paper9.AF
