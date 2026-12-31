import Paper8.RankBound

/-! §10.3. Prüfer bounds add in extensions. Lift generators of the
image, then correct a finite list of discrepancies in the kernel. -/

open Finset
open scoped Classical
namespace Paper8.Dyadic

def Rank (G : Type) [Group G] (r : ℕ) : Prop := PruferBound (⊤ : Subgroup G) r

variable {K G H : Type} [Group K] [Group G] [Group H] {r s : ℕ}

theorem Rank.image {G' : Type} [Group G'] (h : Rank G r) (i : G →* G') :
    PruferBound i.range r := by
  rw [← Subgroup.map_top]
  exact PruferBound.map h i

theorem Rank.extension (i : K →* G) (f : G →* H) (le : f.ker ≤ i.range)
    (h : Rank K r) (h' : Rank H s) : Rank G (r+s) := by
  intro F _
  obtain ⟨T,ht,et⟩ := h' (F.image f) (fun _ _ => Subgroup.mem_top _)
  rw [coe_image,← MonoidHom.map_closure] at et
  let A := Subgroup.closure (F : Set G)
  have hit (t : T) : t.val ∈ A.map f := by
    rw [← show Subgroup.closure (T : Set H) = A.map f from et]
    exact Subgroup.subset_closure t.property
  choose a ha ea using fun t : T => Subgroup.mem_map.mp (hit t)
  let U := univ.image a
  let B := Subgroup.closure (U : Set G)
  have sub : B ≤ A := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact ha t
  have lift (x : F) : f x.val ∈ B.map f := by
    have eq : f x.val ∈ A.map f := Subgroup.mem_map.mpr
      ⟨x.val,Subgroup.subset_closure x.property,rfl⟩
    have inc : A.map f ≤ B.map f := by
      rw [← show Subgroup.closure (T : Set H) = A.map f from et]
      apply (Subgroup.closure_le _).mpr
      intro t ht
      let p : T := ⟨t,ht⟩
      exact ⟨a p,Subgroup.subset_closure (mem_image_of_mem a (mem_univ p)),ea p⟩
    exact inc eq
  choose b hb eb using fun x : F => Subgroup.mem_map.mp (lift x)
  have err (x : F) : x.val * (b x)⁻¹ ∈ i.range := by
    apply le
    rw [MonoidHom.mem_ker,map_mul,map_inv,eb,mul_inv_cancel]
  choose c ec using fun x : F => MonoidHom.mem_range.mp (err x)
  obtain ⟨V,hv,ev⟩ := h (univ.image c) (fun _ _ => Subgroup.mem_top _)
  have im : Subgroup.closure (↑(V.image i) : Set G) =
      Subgroup.closure (i '' (↑(univ.image c) : Set K)) := by
    rw [coe_image,← MonoidHom.map_closure,ev,MonoidHom.map_closure]
  refine ⟨V.image i ∪ U,(card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hv)
    (card_image_le.trans (by simpa using ht))),?_⟩
  rw [coe_union,Subgroup.closure_union,im]
  apply le_antisymm
  · apply sup_le _ sub
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    rw [ec]
    exact A.mul_mem (Subgroup.subset_closure x.property) (A.inv_mem (sub (hb x)))
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    let p : F := ⟨x,hx⟩
    have e : x = i (c p) * b p := by rw [ec,mul_assoc,inv_mul_cancel,mul_one]
    rw [e]
    exact Subgroup.mul_mem_sup (Subgroup.subset_closure
      ⟨_,mem_image_of_mem c (mem_univ p),rfl⟩) (hb p)

end Paper8.Dyadic
