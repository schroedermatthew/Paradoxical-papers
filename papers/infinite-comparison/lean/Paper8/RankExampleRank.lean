import Paper8.RankExampleExtension
import Paper8.RankExampleAction
import Mathlib.Tactic.FieldSimp
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! §10.3. The one-dimensional dyadic group is locally cyclic.
The plane has Prüfer rank at most two and adjoining the dilation
takes the bound to three. -/

open SemidirectProduct Finset
open scoped Classical
noncomputable section
namespace Paper8.Dyadic

theorem rank_z : Rank Z 1 := by
  intro F _
  obtain ⟨a,ea⟩ := (Subgroup.closure (F : Set Z)).isCyclic_iff_exists_zpowers_eq.mp inferInstance
  exact ⟨{a},by simp,by rw [coe_singleton,← Subgroup.zpowers_eq_closure]; exact ea⟩

def den (n : ℕ) : D := ⟨1 / 2^n,n,1,by simp⟩

theorem hit_den (x : Line) : ∃ n : ℕ, ∀ m ≥ n,
    x ∈ (zpowersHom Line (Multiplicative.ofAdd (den m))).range := by
  obtain ⟨n,a,h⟩ := x.toAdd.property
  refine ⟨n,fun m hm => ?_⟩
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨Multiplicative.ofAdd (a*2^b),?_⟩
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change (a*2^b : ℤ) • (1 / (2:ℚ)^(n+b)) = x.toAdd.val
  rw [zsmul_eq_mul]
  push_cast
  rw [← h,pow_add]
  field_simp

theorem rank_line : Rank Line 1 := by
  intro F _
  choose n hn using hit_den
  let m := F.sup n
  exact rank_z.image (zpowersHom Line (Multiplicative.ofAdd (den m))) F
    (fun x hx => hn x m (le_sup hx))

def firstCoord : Line →* PlaneD := MonoidHom.mk' (fun x => Multiplicative.ofAdd (x.toAdd,0))
  (fun _ _ => congrArg Multiplicative.ofAdd (Prod.ext rfl (add_zero _).symm))

def lastCoord : PlaneD →* Line := MonoidHom.mk' (fun x => Multiplicative.ofAdd x.toAdd.2)
  (fun _ _ => rfl)

theorem rank_plane : Rank PlaneD 2 := by
  refine Rank.extension firstCoord lastCoord ?_ rank_line rank_line
  intro x hx
  exact ⟨Multiplicative.ofAdd x.toAdd.1,
    congrArg Multiplicative.ofAdd (Prod.ext rfl (show x.toAdd.2 = 0 from hx).symm)⟩

theorem rank_kernel : Rank N 3 :=
  Rank.extension inl rightHom range_inl_eq_ker_rightHom.ge rank_plane rank_z

theorem rank_projection : PruferBound (rightHom : Second →* Plane.Q).ker 3 := by
  rw [← range_inl_eq_ker_rightHom]
  exact rank_kernel.image inl

end Paper8.Dyadic
