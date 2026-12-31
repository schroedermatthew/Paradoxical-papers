import Paper9.PrimaryFactor

/-! Finite products of Prüfer groups and adjoining a disjoint factor. -/

noncomputable section
namespace Paper9.PrueferProduct

variable {A B : Type} [Group A] [Group B]

lemma transport (h : PrueferProduct A) (e : A ≃* B) : PrueferProduct B := by
  obtain ⟨I,fi,P,gr,hp,⟨f⟩⟩ := h
  exact ⟨I,fi,P,gr,hp,⟨f.trans e⟩⟩

lemma prime_root (h : PrueferProduct A) (p : ℕ) (hp : p.Prime) (a : A) :
    ∃ b : A, b^p = a := by
  obtain ⟨I,fi,P,gr,hP,⟨f⟩⟩ := h
  obtain ⟨x,rfl⟩ := f.surjective a
  choose y hy using fun i => (hP i).prime_root hp (x i)
  have e : y^p = x := funext fun i => (Pi.pow_apply _ _ _).trans (hy i)
  exact ⟨f y,by rw [← map_pow,e]⟩

lemma trivial [Subsingleton A] : PrueferProduct A := by
  let P (_ : Empty) := PUnit
  refine ⟨Empty,inferInstance,P,fun _ => inferInstance,fun i => i.elim,⟨?_⟩⟩
  exact MulEquiv.ofBijective (1 : (∀ i, P i) →* A)
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun a => ⟨1,Subsingleton.elim _ _⟩⟩

lemma cons {U : Type} [CommGroup U] (hu : IsPruefer U) (h : PrueferProduct A) :
    PrueferProduct (U × A) := by
  obtain ⟨I,fi,P,gr,hP,⟨f⟩⟩ := h
  let Q : Option I → Type := fun
    | none => U
    | some i => P i
  let str : ∀ i, CommGroup (Q i) := fun
    | none => inferInstanceAs (CommGroup U)
    | some i => gr i
  have hQ : ∀ i, IsPruefer (Q i) := by
    rintro (_|i)
    · exact hu
    · exact hP i
  let g : (∀ i, Q i) ≃* (U × (∀ i, P i)) :=
    { toEquiv := Equiv.piOptionEquivProd (β := Q)
      map_mul' := fun _ _ => rfl }
  exact ⟨Option I,inferInstance,Q,str,hQ,⟨g.trans ((MulEquiv.refl U).prodCongr f)⟩⟩

variable {D : Type} [CommGroup D]

/-- Multiplication identifies a pair of disjoint subgroups with their join. -/
def joinEquiv (P K : Subgroup D) (hd : Disjoint P K) : P × K ≃* ↥(P ⊔ K) := by
  let f := (P.subtype.coprod K.subtype).codRestrict (P ⊔ K) (fun a =>
    Subgroup.mem_sup.mpr ⟨_,a.1.property,_,a.2.property,rfl⟩)
  apply MulEquiv.ofBijective f
  constructor
  · apply (MonoidHom.ker_eq_bot_iff f).mp
    apply bot_unique
    rintro ⟨x,y⟩ hh
    have he : (x:D) * (y:D) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hh)
    have hxy : (x:D) = (y:D)⁻¹ := eq_inv_of_mul_eq_one_left he
    have hx : (x:D) = 1 :=
      Subgroup.disjoint_def.mp hd x.property (hxy.symm ▸ K.inv_mem y.property)
    rw [hx,one_mul] at he
    exact Prod.ext (Subtype.ext hx) (Subtype.ext he)
  · intro z
    obtain ⟨x,hx,y,hy,e⟩ := Subgroup.mem_sup.mp z.property
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),Subtype.ext e⟩

lemma join {P K : Subgroup D} (hp : IsPruefer P) (h : PrueferProduct K)
    (hd : Disjoint P K) : PrueferProduct ↥(P ⊔ K) :=
  (cons hp h).transport (joinEquiv P K hd)

end Paper9.PrueferProduct
