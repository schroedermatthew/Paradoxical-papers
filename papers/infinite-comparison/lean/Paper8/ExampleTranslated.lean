import Paper8.ExampleDigits
import Paper8.ExampleOpen

/-! §§11.2–11.3. Distinct labels for the action with lattice
translations. A finite return cover on the compact first factor replaces
the four cylinders. Separate its left corrections by spacing the powers
of the shear. At one trial, require success for every correction at once. -/

open Finset
open scoped Classical

namespace Paper8.Digits

variable {Γ Q I X C : Type} [Group Γ] [Group Q] [AddCommGroup I]
    [TopologicalSpace X] [CompactSpace X] [MulAction Q X] [ContinuousConstSMul Q X]
    [TopologicalSpace C] [AddCommGroup C] [CompactSpace C] [IsTopologicalAddGroup C]
    [MulAction Γ (X × (I → C))]

/-- The inverse coordinate map on each left translate of the shear
powers is affine in the exponent. Lattice translations allow an arbitrary
common offset to be subtracted from the input sites. -/
theorem translated_cover (π : Γ →* Q)
    (θ : C) (ht : DenseRange fun n : ℤ => n • θ)
    (hm : MulAction.IsMinimal Q X) (u : Q) (hu : Function.Injective fun n : ℕ => u^n)
    (site : Q → I → I)
    (linear : ∀ (a : Q) (v : I), ∃ c b : I, ∀ n : ℕ, site (a * u^n) v = c + n • b)
    (lift : ∀ (a : Q) (w : I) {d : ℕ} (v : Fin d → I), Function.Injective v →
      ∀ f : Fin d → ℤ, ∃ g : Γ, π g = a ∧ ∀ y : X × (I → C),
        (g • y).1 = a • y.1 ∧ ∀ j, (g • y).2 (v j) = y.2 (site a (v j) - w) + f j • θ)
    {O : Set (X × (I → C))} (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ F : Finset Γ, ReturnCover F O ∧ Set.InjOn π (↑F : Set Γ) := by
  obtain ⟨U,d,v,V,hU,hne,inj,hV,sub⟩ := cylinder ho hn
  obtain ⟨D,hD⟩ := exists_return_cover ((minimal_iff_hits Q X).mp hm) hU hne
  obtain ⟨k,_,apart⟩ := spacing u hu (Subtype.val : D → Q) Subtype.val_injective
  obtain ⟨E,hE,good⟩ := finite_choices hV θ ht
  let : Nonempty E := hE.to_subtype
  choose pick hpick hhit using good
  obtain ⟨m,hm',choices'⟩ := choices D E E d
  obtain ⟨lamp,success⟩ := choices' (fun _ _ e => e)
  choose c b affine using fun (a : D) (j : Fin d) => linear a.val (v j)
  let slope (a : D) (j : Fin d) := k • b a j
  let P := Fin d → Fin m
  let q (t : P) (a : D) := a.val * u^(code t*k)
  have sites (t : P) (a : D) (j : Fin d) :
      site (q t a) (v j) - offset slope a t = read (m := m) c slope (key a t j) := by
    rw [read_eq]
    unfold q
    rw [affine,mul_smul]
  choose g label act using fun (t : P) (a : D) =>
    lift (q t a) (offset slope a t) v inj (fun j => (lamp t a j).val j)
  let moves (p : P × D) := g p.1 p.2
  refine ⟨univ.image moves,?_,?_⟩
  · intro y
    let pattern (p : Input D d m) : E := ⟨pick (y.2 (read c slope p)),hpick _⟩
    obtain ⟨t,ok⟩ := success pattern
    obtain ⟨a,ha,hy⟩ := hD ((u^(code t*k)) • y.1)
    let i : D := ⟨a,ha⟩
    refine ⟨g t i,mem_image_of_mem moves (mem_univ (t,i)),sub _ ?_ ?_⟩
    · rw [(act t i y).1,show q t i = a * u^(code t*k) from rfl,mul_smul]
      exact hy
    · intro j
      rw [(act t i y).2 j,sites,ok]
      exact hhit _ _
  · intro x hx y hy he
    obtain ⟨⟨t,a⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨t',a'⟩,_,rfl⟩ := mem_image.mp hy
    change π (g t a) = π (g t' a') at he
    rw [label,label] at he
    obtain ⟨rfl,eq⟩ := apart a a' (code t) (code t') he
    have : t = t' := code_injective (by omega) eq
    subst t'
    rfl

/-- An attained injectively labeled return cover proves multiplicity
one without needing a separate minimality hypothesis. -/
theorem one_of_cover {G Y : Type} [Group G] [MulAction G Y] (π : G →* Q)
    {O : Set Y} (hn : O.Nonempty)
    (cover : ∃ F : Finset G, ReturnCover F O ∧ Set.InjOn π (↑F : Set G)) :
    mπ π O = 1 := by
  obtain ⟨F,hF,hπ⟩ := cover
  have le := (mπ_le π hF).trans ((repetitions_le_one π F).mpr hπ)
  let : Nonempty Y := hn.to_type
  have mem : ∃ T : Finset G, ReturnCover T O ∧ repetitions π T = mπ π O :=
    Nat.sInf_mem (s := {r | ∃ T : Finset G, ReturnCover T O ∧ repetitions π T = r})
      ⟨_,F,hF,rfl⟩
  obtain ⟨T,hT,ht⟩ := mem
  obtain ⟨g,hg⟩ := hT.nonempty
  have bound := (repetitions_le_iff π T _).mp ht.le (π g)
  apply le.antisymm
  apply lt_of_lt_of_le _ bound
  exact card_pos.mpr ⟨g,mem_filter.mpr ⟨hg,rfl⟩⟩

end Paper8.Digits
