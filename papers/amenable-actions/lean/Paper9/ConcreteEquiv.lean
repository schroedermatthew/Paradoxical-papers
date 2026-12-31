import Paper9.Concrete

/-! The compatible generator presentation used in §5.3 is equivalent
to the usual group of p-power roots of unity in the complex unit circle. -/

namespace Paper9

variable {A B : Type} [CommGroup A] [CommGroup B]

/-- The union of the cyclic groups on corresponding pairs of generators
is a graph. The equal orders make both projections injective. -/
private theorem paired_generators (u : ℕ → A) (v : ℕ → B) (p : ℕ)
    (ord : ∀ n, orderOf (u n) = orderOf (v n))
    (hu : ∀ n, (u (n+1)) ^ p = u n) (hv : ∀ n, (v (n+1)) ^ p = v n)
    (cu : ∀ x, ∃ n, x ∈ Subgroup.zpowers (u n))
    (cv : ∀ y, ∃ n, y ∈ Subgroup.zpowers (v n)) : Nonempty (A ≃* B) := by
  let w (n : ℕ) := (u n, v n)
  let S (n : ℕ) := Subgroup.zpowers (w n)
  have mono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro n
    apply Subgroup.zpowers_le.mpr
    have he : w (n+1) ^ p = w n := Prod.ext (hu n) (hv n)
    exact he ▸ (S (n+1)).pow_mem (Subgroup.mem_zpowers _) p
  let H := ⨆ n, S n
  let f := (MonoidHom.fst A B).comp H.subtype
  let g := (MonoidHom.snd A B).comp H.subtype
  have same (x : H) : f x = 1 ↔ g x = 1 := by
    obtain ⟨n,hn⟩ := (Subgroup.mem_iSup_of_directed mono.directed_le).mp x.property
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hn
    change x.val.1 = 1 ↔ x.val.2 = 1
    rw [← hi]
    change (u n)^i = 1 ↔ (v n)^i = 1
    rw [← orderOf_dvd_iff_zpow_eq_one, ← orderOf_dvd_iff_zpow_eq_one, ord]
  have pair (x y : H) : f x = f y ↔ g x = g y := by
    simpa only [map_mul, map_inv, mul_inv_eq_one] using same (x * y⁻¹)
  have ext (x y : H) (h : f x = f y) : x = y :=
    Subtype.ext (Prod.ext h ((pair x y).mp h))
  have hf : Function.Bijective f := by
    refine ⟨fun x y => ext x y, ?_⟩
    intro x
    obtain ⟨n, hn⟩ := cu x
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hn
    exact ⟨⟨(w n)^i, le_iSup S n (Subgroup.mem_zpowers_iff.mpr ⟨i,rfl⟩)⟩, hi⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => ext x y ((pair x y).mpr h), ?_⟩
    intro y
    obtain ⟨n, hn⟩ := cv y
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hn
    exact ⟨⟨(w n)^i, le_iSup S n (Subgroup.mem_zpowers_iff.mpr ⟨i,rfl⟩)⟩, hi⟩
  exact ⟨(MulEquiv.ofBijective f hf).symm.trans (MulEquiv.ofBijective g hg)⟩

theorem IsPruefer.of_equiv (h : IsPruefer A) (e : A ≃* B) : IsPruefer B := by
  obtain ⟨p,hp,u,ord,root,all⟩ := h
  refine ⟨p,hp,fun n => e (u n),fun n => (e.orderOf_eq _).trans (ord n),?_,?_⟩
  · intro n
    rw [← map_pow, root]
  · intro y
    obtain ⟨n,hn⟩ := all (e.symm y)
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hn
    exact ⟨n,Subgroup.mem_zpowers_iff.mpr ⟨i,by rw [← map_zpow, hi, e.apply_symm_apply]⟩⟩

theorem isPruefer_iff_equiv :
    IsPruefer A ↔ ∃ p : ℕ, p.Prime ∧ Nonempty (A ≃* Pruefer p) := by
  constructor
  · rintro ⟨p,hp,u,ord,root,all⟩
    exact ⟨p,hp,paired_generators u (Pruefer.generator hp) p
      (fun n => (ord n).trans (Pruefer.order hp n).symm)
      root (Pruefer.compatible hp) all (Pruefer.covers hp)⟩
  · rintro ⟨p,hp,⟨e⟩⟩
    exact (isPruefer hp).of_equiv e.symm


/-- The finite index type may be empty. Repetitions of a prime are allowed. -/
theorem prueferProduct_iff_equiv {G : Type} [Group G] :
    PrueferProduct G ↔ ∃ (I : Type) (_ : Finite I) (p : I → ℕ),
      (∀ i, (p i).Prime) ∧ Nonempty ((∀ i, Pruefer (p i)) ≃* G) := by
  constructor
  · rintro ⟨I,hI,P,inst,hP,⟨e⟩⟩
    choose p hp he using fun i => isPruefer_iff_equiv.mp (hP i)
    exact ⟨I,hI,p,hp,⟨(MulEquiv.piCongrRight
      (fun i => (Classical.choice (he i)).symm)).trans e⟩⟩
  · rintro ⟨I,hI,p,hp,he⟩
    exact ⟨I,hI,fun i => Pruefer (p i),fun i => inferInstance,fun i => isPruefer (hp i),he⟩

theorem centralPruefer_iff_equiv {G : Type} [Group G] :
    CentralPruefer G ↔ ∃ A : Subgroup G, A ≤ Subgroup.center G ∧ A.FiniteIndex ∧
      ∃ (I : Type) (_ : Finite I) (p : I → ℕ),
      (∀ i, (p i).Prime) ∧ Nonempty ((∀ i, Pruefer (p i)) ≃* A) := by
  simp only [CentralPruefer, prueferProduct_iff_equiv]

end Paper9
