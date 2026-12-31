import Paper7.LayerShiftBase
import Mathlib.GroupTheory.CoprodI

/-! # Paper 7, §14.4. Finite witnesses on the nonfree locus

Follow a reduced stabilizer word, reserving the color of the next step at
each point reached. On the first repetition the finite table closes up:
if the returning point has the same color, use its earlier witness in
that same factor. This includes a one-letter stabilizer.
-/

noncomputable section
open Function Set Classical Monoid Monoid.CoprodI Paper7.Layer
namespace Paper7.MarksGame
abbrev ProductOf (I H : Type) [Group H] := CoprodI (fun _ : I => H)
variable {I H G : Type} [Group H] [Group G]

def factorMap (e : ProductOf I H ≃* G) (i : I) : H →* G :=
  e.toMonoidHom.comp (of (M := fun _ : I => H) (i := i))

namespace Table
variable (j : I → H →* G) (f : (G → Cantor) → I)

def Supported (s : Set (G → Cantor)) (x : G → Cantor) : Prop :=
  ∃ h : H, h ≠ 1 ∧ shift (j (f x) h) x ∈ s ∧
    (shift (j (f x) h) x = x ∨ f (shift (j (f x) h) x) ≠ f x)

def Valid (s : Set (G → Cantor)) := ∀ x ∈ s, Supported j f s x

theorem restrictColor {s t : Set (G → Cantor)} {x : G → Cantor} (hx : x ∈ s)
    (h : Supported j f s x) {d : (G → Cantor) → I} (hd : EqOn f d s) (ht : s ⊆ t) :
    Supported j d t x := by
  obtain ⟨a,ha,m,q⟩ := h
  refine ⟨a,ha,?_⟩
  rw [← hd hx]
  exact ⟨ht m,q.imp_right fun ne e => ne ((hd m).trans e)⟩

private theorem close {s : Set (G → Cantor)} {x : G → Cantor}
    (prev : ∀ z ∈ s, z ≠ x → Supported j f s z)
    (a : H) (ha : a ≠ 1) (m : shift (j (f x) a) x ∈ s) :
    Valid j f s := by
  intro z hz
  by_cases zz : z = x
  · subst z
    let y := shift (j (f x) a) x
    by_cases e : y = x ∨ f y ≠ f x
    · exact ⟨a,ha,m,e⟩
    push Not at e
    obtain ⟨b,nb,hb,t⟩ := prev y m e.1
    rw [e.2] at hb t
    rcases t with t|t
    · have u : shift (j (f x) (a⁻¹*b*a)) x = x := by
        rw [map_mul,map_mul,shift_mul,shift_mul]
        change shift _ (shift _ y) = _
        rw [t]
        unfold y
        rw [← shift_mul,← map_mul,inv_mul_cancel,map_one,shift_one]
      refine ⟨a⁻¹*b*a,?_,by rw [u];exact hz,Or.inl u⟩
      intro l
      exact nb (by simpa [mul_assoc] using congrArg (fun v => a*v*a⁻¹) l)
    · have u : shift (j (f x) (b*a)) x = shift (j (f x) b) y := by
        rw [map_mul,shift_mul]
      refine ⟨b*a,?_,by rw [u];exact hb,Or.inr ?_⟩
      · intro l
        rw [l,map_one,shift_one] at u
        exact t (congrArg f u.symm)
      · rw [u]
        exact t
  · exact prev z hz zz

def Domain (x : G → Cantor) := ∃ s : Set (G → Cantor), s.Finite ∧
  s ⊆ range (fun g => shift g x) ∧ x ∈ s ∧ Valid j f s

abbrev Letter (I H : Type) := Σ _ : I, H

private theorem follow (x : G → Cantor) (a : Letter I H) (w : List (Letter I H))
    (nz : ∀ b ∈ a::w, b.2 ≠ 1)
    (red : (a::w).IsChain (fun b c => b.1 ≠ c.1))
    (s : Set (G → Cantor)) (fin : s.Finite) (sub : s ⊆ range (fun g => shift g x))
    (root : x ∈ s) (y : G → Cantor) (hy : y ∈ s)
    (p : f y = a.1) (prev : ∀ z ∈ s, z ≠ y → Supported j f s z)
    (back : shift ((List.map (fun b => j b.1 b.2) (a::w)).prod)⁻¹ y = x) :
    ∃ d, Domain j d x := by
  induction w generalizing a s y f
  all_goals
    let u := shift (j (f y) a.2⁻¹) y
    have ha : a.2⁻¹ ≠ 1 := inv_ne_one.mpr (nz a (by simp))
    by_cases hu : u ∈ s
    · exact ⟨f,s,fin,sub,root,close j f prev _ ha hu⟩
    rw [List.map_cons,List.prod_cons,mul_inv_rev,shift_mul,← map_inv,← p] at back
  · rw [List.map_nil,List.prod_nil,inv_one,shift_one] at back
    change u = x at back
    exact (hu (back.symm ▸ root)).elim
  · rename_i b w ih
    obtain ⟨ne,tail⟩ := List.isChain_cons_cons.mp red
    let d := Function.update f u b.1
    have same : EqOn f d s := fun z hz =>
      (Function.update_of_ne (show z ≠ u from fun e => hu (e ▸ hz)) _ _).symm
    have du : d u = b.1 := Function.update_self ..
    have step : Supported j d (insert u s) y := by
      refine ⟨a.2⁻¹,ha,?_⟩
      rw [← same hy]
      exact ⟨mem_insert _ _,Or.inr (by change d u ≠ f y;rw [du,p];exact ne.symm)⟩
    have um : u ∈ range (fun g => shift g x) := by
      obtain ⟨g,hg⟩ := sub hy
      change shift g x = y at hg
      exact ⟨j (f y) a.2⁻¹ * g,by dsimp only;rw [shift_mul,hg]⟩
    refine ih d b (fun c hc => nz c (List.mem_cons_of_mem _ hc)) tail
      (insert u s) (fin.insert u) (insert_subset um sub) (mem_insert_of_mem _ root)
      u (mem_insert _ _) du ?_ back
    intro z hz diff
    have old := (mem_insert_iff.mp hz).resolve_left diff
    by_cases zy : z = y
    · exact zy.symm ▸ step
    exact restrictColor j f old (prev z old zy) same (subset_insert _ _)

theorem of_not_free (e : ProductOf I H ≃* G) (x : G → Cantor) (hx : x ∉ free G) :
    ∃ f, Domain (factorMap e) f x := by
  change ¬∀ g : G, g ≠ 1 → shift g x ≠ x at hx
  push Not at hx
  obtain ⟨g,hg,h⟩ := hx
  let w := Word.equiv (e.symm g⁻¹)
  have prod : e w.prod = g⁻¹ := by
    change e (Word.equiv.symm (Word.equiv (e.symm g⁻¹))) = g⁻¹
    rw [Equiv.symm_apply_apply,MulEquiv.apply_symm_apply]
  have back : shift ((w.toList.map (fun b => factorMap e b.1 b.2)).prod)⁻¹ x = x := by
    unfold Word.prod at prod
    rw [map_list_prod,List.map_map] at prod
    change (w.toList.map (fun b => factorMap e b.1 b.2)).prod = g⁻¹ at prod
    rw [prod,inv_inv,h]
  have red := w.chain_ne
  have nz := w.ne_one
  cases eq : w.toList with
  | nil =>
    unfold Word.prod at prod
    rw [eq,List.map_nil,List.prod_nil,map_one] at prod
    exact (inv_ne_one.mpr hg prod.symm).elim
  | cons a t =>
    rw [eq] at nz red back
    refine follow (factorMap e) (fun _ => a.1) x a t nz red {x} (finite_singleton _)
      (singleton_subset_iff.mpr ⟨1,shift_one x⟩) rfl x rfl rfl ?_ back
    exact fun z hz hne => (hne (mem_singleton_iff.mp hz)).elim

end Table
end Paper7.MarksGame
