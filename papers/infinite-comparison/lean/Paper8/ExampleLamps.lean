import Paper8.WreathDefs
import Paper8.ExampleOpen
import Mathlib.Tactic.Abel

/-! §§10.1, 11. Lamp rotations with an arbitrary compact first factor.
The group of site permutations acts on that factor through a quotient. -/

open scoped Classical
noncomputable section
namespace Paper8.Rotate

abbrev Z := Multiplicative ℤ

variable {R Q X C I : Type} [Group R] [Group Q] [MulAction R I] [MulAction Q X]
    [AddCommGroup C]

@[instance_reducible] def action (X I : Type) [MulAction R I] [MulAction Q X] (θ : C)
    (ρ : R →* Q) : MulAction (Wreath Z R I) (X × (I → C)) where
  smul g y := (ρ g.right • y.1,fun v => y.2 (g.right⁻¹ • v) + (g.left.val v).toAdd • θ)
  one_smul y := by
    refine Prod.ext ?_ (funext fun v => ?_)
    · change ρ 1 • y.1 = y.1
      rw [map_one,one_smul]
    · change y.2 ((1:R)⁻¹ • v) + (0:ℤ) • θ = y.2 v
      simp
  mul_smul g h y := by
    refine Prod.ext ?_ (funext fun v => ?_)
    · change ρ (g.right * h.right) • y.1 = ρ g.right • ρ h.right • y.1
      rw [map_mul,mul_smul]
    · change y.2 ((g.right * h.right)⁻¹ • v) +
        ((g.left.val v).toAdd + (h.left.val (g.right⁻¹ • v)).toAdd) • θ =
          y.2 (h.right⁻¹ • g.right⁻¹ • v) + (h.left.val (g.right⁻¹ • v)).toAdd • θ +
            (g.left.val v).toAdd • θ
      rw [mul_inv_rev,mul_smul,add_smul]
      abel

def label (ρ : R →* Q) (I : Type) [MulAction R I] : Wreath Z R I →* Q :=
  ρ.comp (Wreath.projection Z R I)

theorem finite_lamps {d : ℕ} (v : Fin d → I) (hv : Function.Injective v) (f : Fin d → ℤ) :
    ∃ z : lamps Z I, ∀ j, (z.val (v j)).toAdd = f j := by
  let l : I → Z := Function.extend v (fun j => Multiplicative.ofAdd (f j)) (fun _ => 1)
  have hs : Function.HasFiniteMulSupport l := by
    apply (Set.finite_range v).subset
    intro i hi
    by_contra hn
    apply hi
    simp [l,show ¬ ∃ j, v j = i from hn]
  exact ⟨⟨l,hs⟩,fun j => hv.extend_apply (fun j => Multiplicative.ofAdd (f j)) (fun _ => 1) j⟩

variable [TopologicalSpace X]
    [TopologicalSpace C] [CompactSpace C] [IsTopologicalAddGroup C]

theorem minimal (θ : C) (ht : DenseRange fun z : ℤ => z • θ)
    (ρ : R →* Q) (hs : Function.Surjective ρ) (hm : MulAction.IsMinimal Q X) :
    let _ := action X I θ ρ
    MulAction.IsMinimal (Wreath Z R I) (X × (I → C)) := by
  let _ := action X I θ ρ
  apply (minimal_iff_hits _ _).mpr
  intro y O ho hn
  obtain ⟨U,d,v,V,hU,hne,inj,hV,sub⟩ := Digits.cylinder ho hn
  obtain ⟨q,hq⟩ := (minimal_iff_hits Q X).mp hm y.1 U hU hne
  obtain ⟨r,rfl⟩ := hs q
  obtain ⟨E,_,good⟩ := Digits.finite_choices hV θ ht
  choose p _ hp using good
  obtain ⟨l,hl⟩ := finite_lamps v inj (fun j => p (y.2 (r⁻¹ • v j)) j)
  refine ⟨⟨l,r⟩,sub _ hq (fun j => ?_)⟩
  change y.2 (r⁻¹ • v j) + (l.val (v j)).toAdd • θ ∈ V j
  rw [hl]
  exact hp _ _

omit [CompactSpace C] in
theorem continuous [ContinuousConstSMul Q X] (θ : C) (ρ : R →* Q) :
    let _ := action X I θ ρ
    ContinuousConstSMul (Wreath Z R I) (X × (I → C)) := by
  let _ := action X I θ ρ
  constructor
  intro g
  exact ((continuous_const_smul (ρ g.right)).comp continuous_fst).prodMk
    (continuous_pi fun v => ((continuous_apply (g.right⁻¹ • v)).comp continuous_snd).add
      continuous_const)

end Paper8.Rotate
