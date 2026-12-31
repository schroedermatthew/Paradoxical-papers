import Paper6.Coding

/-! # From one Borel completion to the common Borel action (§7.3)
Repacking takes place only at unprescribed sites. The legal labels are
specified by the range of the coordinate map on the empty-row model. -/
namespace Paper6
open Function Set

/-- §7.3. The assumptions on the retained values say which coordinates
determine the point and where a label may be changed. No inverse or
injection in the reverse direction is assumed. -/
theorem isomorphism_of_codes {Γ T R L A : Type} [Group Γ] [MulAction Γ T]
    [MulAction Γ A] [MulAction Γ L] [MulAction Γ R] [Countable T]
    [MeasurableSpace R] [StandardBorelSpace R] [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace L] [StandardBorelSpace L] [Nonempty A] [Nonempty L]
    (p : A → R) (q : L → R) (old : A → T → Bits) (b : L → T → Bits)
    (free : R → T → Prop) (width : T → ℕ) (value : L → T → ℕ)
    (mp : Measurable p) (mq : Measurable q) (mo : Measurable old) (mb : Measurable b)
    (mf : ∀ t, MeasurableSet {x | free (q x) t}) (mv : ∀ t, Measurable fun x => value x t)
    (ep : ∀ (g : Γ) x, p (g • x) = g • p x)
    (eqv : ∀ (g : Γ) x, q (g • x) = g • q x)
    (eo : ∀ (g : Γ) x t, old (g • x) (g • t) = old x t)
    (eb : ∀ (g : Γ) x t, b (g • x) (g • t) = b x t)
    (ef : ∀ (g : Γ) r t, free (g • r) (g • t) ↔ free r t)
    (ew : ∀ (g : Γ) t, width (g • t) = width t)
    (ev : ∀ (g : Γ) x t, value (g • x) (g • t) = value x t)
    (bound : ∀ x t, free (q x) t → value x t < width t)
    (unique : Injective (fun a => (p a, old a)))
    (determined : ∀ x y, q x = q y → b x = b y →
      (∀ t, free (q x) t → value x t = value y t) → x = y)
    (legal : ∀ x (c : T → Bits), (∀ t, ¬free (q x) t → c t = b x t) →
      ∃ a, p a = q x ∧ old a = c)
    (u : A → L) (mu : Measurable u) (eu : ∀ (g : Γ) x, u (g • x) = g • u x)
    (base : ∀ a, q (u a) = p a) (labels : ∀ a, b (u a) = old a) :
    ∃ e : A ≃ᵐ L, (∀ (g : Γ) x, e (g • x) = g • e x) ∧ ∀ x, q (e x) = p x := by
  let read : A → R × (T → Bits) := fun a => (p a,old a)
  have emb : MeasurableEmbedding read := (mp.prodMk mo).measurableEmbedding unique
  let code := packed q b free width value
  let w (x : L) := emb.invFun (q x,code x)
  have recover (x) : read (w x) = (q x,code x) := by
    obtain ⟨a,ha,hb⟩ := legal x (code x) (by
      intro t ht
      simp [code,packed,ht])
    have eq : (q x,code x) = read a := Prod.ext ha.symm hb.symm
    unfold w
    rw [eq,emb.leftInverse_invFun]
  have pw (x) : p (w x) = q x := (Prod.mk.inj (recover x)).1
  have ow (x) : old (w x) = code x := (Prod.mk.inj (recover x)).2
  refine borel_over p q u w mu (emb.measurable_invFun.comp
    (mq.prodMk (packed_measurable q b free width value mb mf mv))) ?_ ?_ eu ?_ base pw
  · intro a a' h
    apply unique
    exact Prod.ext ((base a).symm.trans ((congrArg q h).trans (base a')))
      ((labels a).symm.trans ((congrArg b h).trans (labels a')))
  · intro x y e
    apply packed_injective q b free width value bound determined
    exact (recover x).symm.trans ((congrArg read e).trans (recover y))
  · intro g x
    apply unique
    change (p (w (g • x)), old (w (g • x))) = (p (g • w x), old (g • w x))
    refine Prod.ext (by simp only [pw,ep,eqv]) ?_
    funext t
    obtain ⟨s,rfl⟩ := MulAction.surjective g t
    change old (w (g • x)) (g • s) = old (g • w x) (g • s)
    rw [ow,eo,ow]
    exact packed_equivariant q b free width value eqv eb ef ew ev g x s

end Paper6
