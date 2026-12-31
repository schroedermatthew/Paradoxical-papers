import Paper9.AbsorbCharts
import Mathlib.Data.Fintype.EquivFin

/-! §6.1. Reserve a distinct old class disjoint from the forbidden
set for each point of that set in a new class. -/

open Set
namespace Paper9.Absorb
variable {X : Type}

noncomputable def pick (s : Set X) (h : s.Nonempty) := h.some

lemma pick_mem {s : Set X} (h : s.Nonempty) : pick s h ∈ s := h.some_mem

lemma pick_eq {s t : Set X} {hs : s.Nonempty} {ht : t.Nonempty} (e : s = t) :
    pick s hs = pick t ht := by
  subst t
  rfl

lemma embedding_card (I J : Type) [Finite I] [Finite J] (le : Nat.card I ≤ Nat.card J) :
    Nonempty (I ↪ J) := by
  let : Fintype I := Fintype.ofFinite I
  let : Fintype J := Fintype.ofFinite J
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Nat.card_eq_fintype_card] using le

variable {T : X → X → Prop} {N : ℕ}

lemma reserve {B C : Set X} (e : Equivalence T) (fb : B.Finite)
    (sub : C ⊆ B) (pos : 0 < N) (bound : ∀ x, {y | T x y}.Finite ∧ {y | T x y}.ncard ≤ N)
    (room : C.ncard * (2*N) ≤ B.ncard) :
    ∃ r : C → X, (∀ c, ∃ y ∈ B, T (r c) y) ∧
      (∀ c, ∀ z ∈ C, ¬ T (r c) z) ∧ ∀ c d, T (r c) (r d) → c = d := by
  let f (x : X) := pick {y | T x y} ⟨x,e.refl x⟩
  have same {x y} (h : T x y) : f x = f y := by
    apply pick_eq
    ext z
    exact ⟨fun a => e.trans (e.symm h) a,fun a => e.trans h a⟩
  have rel (x) : T x (f x) := pick_mem (s := {y | T x y}) ⟨x,e.refl x⟩
  let D := f '' B
  let H := f '' C
  have fc := fb.subset sub
  have fd : D.Finite := fb.image f
  have fh : H.Finite := fc.image f
  let : Finite D := fd.to_subtype
  have le : B.ncard ≤ D.ncard * N := by
    have emb (z : X) : Nonempty ({y | T z y} ↪ Fin N) := by
      let : Finite {y | T z y} := (bound z).1.to_subtype
      apply embedding_card
      rw [Nat.card_coe_set_eq,Nat.card_fin]
      exact (bound z).2
    let g (z) := Classical.choice (emb z)
    let k (y : B) : D × Fin N :=
      (⟨f y,mem_image_of_mem _ y.property⟩,g (f y) ⟨y,e.symm (rel y)⟩)
    have inj : Function.Injective k := by
      rintro ⟨x,hx⟩ ⟨y,hy⟩ h
      have eq : f x = f y := congrArg (fun p : D × Fin N => p.1.val) h
      have ev : g (f x) ⟨x,e.symm (rel x)⟩ = g (f y) ⟨y,e.symm (rel y)⟩ :=
        congrArg Prod.snd h
      have aux {a b : X} {u : {z | T a z}} {v : {z | T b z}} (ab : a = b)
          (h : g a u = g b v) : u.val = v.val := by
        subst b
        exact congrArg Subtype.val ((g a).injective h)
      exact Subtype.ext (aux eq ev)
    simpa only [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_fin] using
      Nat.card_le_card_of_injective k inj
  rw [← Nat.mul_assoc] at room
  have many := Nat.le_of_mul_le_mul_right (room.trans le) pos
  have diff := D.ncard_le_ncard_sdiff_add_ncard H fh
  have d : H.ncard ≤ C.ncard := ncard_image_le fc
  let : Finite C := fc.to_subtype
  let : Finite (D \ H : Set X) := fd.sdiff.to_subtype
  obtain ⟨g⟩ := embedding_card C ↥(D \ H) (by rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]; omega)
  refine ⟨fun c => (g c).val,?_,?_,?_⟩
  all_goals dsimp only
  · intro c
    obtain ⟨y,hy,eq⟩ := (g c).property.1
    exact ⟨y,hy,eq ▸ e.symm (rel y)⟩
  · intro c z hz r
    obtain ⟨y,_,eq⟩ := (g c).property.1
    exact (g c).property.2 ⟨z,hz,(same (e.trans (e.symm r) (eq ▸ e.symm (rel y)))).trans eq⟩
  · intro c d r
    apply g.injective
    apply Subtype.ext
    obtain ⟨y,_,ey⟩ := (g c).property.1
    obtain ⟨z,_,ez⟩ := (g d).property.1
    exact ey.symm.trans ((same (e.trans (ey ▸ rel y) (e.trans r
      (ez ▸ e.symm (rel z))))).trans ez)

end Paper9.Absorb
