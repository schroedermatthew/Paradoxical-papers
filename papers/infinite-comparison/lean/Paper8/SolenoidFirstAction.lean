import Paper8.SolenoidEmbedding
import Paper8.ExampleSolenoidTransfer
import Paper8.ExampleEndsFree

/-! §10.4. The first action on the product of the tree boundary
factor and an independent solenoid at each free group element. -/

open Paper8.Plane Paper8.Dyadic
open scoped Classical
noncomputable section
namespace Paper8.Solenoid

abbrev K₁ := Ends.Space × (Q → S)

def lamp (t : ℝ) (g : BS) (x : S) : S := J t g.left.toAdd + dil g.right x

theorem lamp_mul (t : ℝ) (g h : BS) (x : S) :
    lamp t (g*h) x = lamp t g (lamp t h x) := by
  change J t (g.left.toAdd + (scale g.right h.left).toAdd) + dil (g.right * h.right) x = _
  rw [map_add,intertwine scale scale_z,dil_mul,add_assoc]
  unfold lamp
  rw [map_add]

theorem lamp_one (t : ℝ) (x : S) : lamp t 1 x = x := by
  change J t 0 + dil 1 x = x
  rw [map_zero,dil_one,zero_add]

theorem lamp_cont (t : ℝ) (g : BS) : Continuous (lamp t g) :=
  continuous_const.add (dil_continuous g.right)

@[instance_reducible] def first (t : ℝ) : MulAction First K₁ where
  smul g y := (g.right • y.1,fun i => lamp t (g.left.val i) (y.2 (g.right⁻¹ * i)))
  one_smul y := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact one_smul Q y.1
    · change lamp t 1 (y.2 ((1:Q)⁻¹ * i)) = y.2 i
      rw [lamp_one,inv_one,one_mul]
  mul_smul g h y := by
    refine Prod.ext (mul_smul g.right h.right y.1) (funext fun i => ?_)
    change lamp t (g.left.val i * h.left.val (g.right⁻¹ * i))
      (y.2 ((g.right * h.right)⁻¹ * i)) = _
    rw [lamp_mul,mul_inv_rev,mul_assoc]
    rfl

theorem first_continuous (t : ℝ) : let _ := first t; ContinuousConstSMul First K₁ := by
  intro _
  constructor
  intro g
  exact ((continuous_const_smul g.right).comp continuous_fst).prodMk (continuous_pi fun i =>
    (lamp_cont t (g.left.val i)).comp ((continuous_apply (g.right⁻¹ * i)).comp continuous_snd))

/-- Use only integer translations for reaching a cylinder. -/
private theorem translations (t : ℝ) (p : lamps Z Q) :
    ∃ l : lamps BS Q, ∀ i x, lamp t (l.val i) x = x + (p.val i).toAdd • curve t := by
  let f (i : Q) : BS := ⟨Multiplicative.ofAdd ((p.val i).toAdd • u),1⟩
  have fin : Function.HasFiniteMulSupport f := by
    apply (show (Function.mulSupport p.val).Finite from p.property).subset
    intro i h
    change p.val i ≠ 1
    intro e
    apply h
    refine SemidirectProduct.ext ?_ rfl
    change Multiplicative.ofAdd ((p.val i).toAdd • u) = (1 : Line)
    rw [e]
    change Multiplicative.ofAdd ((0:ℤ) • u) = (1 : Line)
    rw [zero_smul]
    rfl
  refine ⟨⟨f,fin⟩,fun i x => ?_⟩
  change J t ((p.val i).toAdd • u) + dil 1 x = _
  rw [map_zsmul,J_u,dil_one,add_comm]

theorem first_minimal (t : ℝ) (ht : Irrational t) :
    let _ := first t
    MulAction.IsMinimal First K₁ := by
  let _ := first t
  apply (minimal_iff_hits _ _).mpr
  intro y O ho hn
  obtain ⟨U,d,v,T,hu,ne,inj,hT,sub⟩ := Digits.cylinder ho hn
  obtain ⟨q,hq⟩ := (minimal_iff_hits _ _).mp Ends.minimal y.1 U hu ne
  obtain ⟨E,_,good⟩ := Digits.finite_choices hT (curve t) (dense ht)
  choose p _ hp using good
  obtain ⟨l,hl⟩ := Rotate.finite_lamps v inj (fun j => p (y.2 (q⁻¹ * v j)) j)
  obtain ⟨b,hb⟩ := translations t l
  refine ⟨⟨b,q⟩,sub _ hq (fun j => ?_)⟩
  change lamp t (b.val (v j)) (y.2 (q⁻¹ * v j)) ∈ T j
  rw [hb,hl]
  exact hp _ _

end Paper8.Solenoid
