import SparseErrors.Block
import SparseErrors.Selection

/-! # Counting visits by a classwise comparison, even for nonfree actions -/

noncomputable section
namespace SparseErrors.Tiles
open scoped Classical Pointwise
open Set Filter Topology
open Accounting
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

/-- A finite injection with a specified number of slots per destination. -/
theorem slots {α : Type} (S T : Finset α) (n : ℕ) :
    ∃ p : α → ℕ × α, S.card ≤ n * T.card →
      (∀ x ∈ S, (p x).1 < n ∧ (p x).2 ∈ T) ∧ Set.InjOn p S := by
  by_cases h : S.card ≤ n * T.card
  swap
  · exact ⟨fun x => (0,x),fun e => (h e).elim⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin n × ↥T) by simpa using h)
  let p (x : α) := if hx : x ∈ S then ((e ⟨x,hx⟩).1.val,(e ⟨x,hx⟩).2.val) else (0,x)
  refine ⟨p,fun _ => ⟨?_,?_⟩⟩
  · intro x hx
    simp only [p,dite_eq_left hx]
    exact ⟨(e ⟨x,hx⟩).1.prop,(e ⟨x,hx⟩).2.prop⟩
  intro x hx y hy eq
  simp only [p,dite_eq_left (show x ∈ S from hx),dite_eq_left (show y ∈ S from hy),Prod.mk.injEq] at eq
  exact congrArg Subtype.val (e.injective (show e ⟨x,hx⟩ = e ⟨y,hy⟩ from
    Prod.ext (Fin.ext eq.1) (Subtype.ext eq.2)))

variable {D : Finset G} (u : Approximation X D)

theorem same_block {x y : X} (r : u.rel x y) : block u x = block u y := by
  ext z
  rw [mem_block,mem_block]
  exact ⟨u.eqv.trans (u.eqv.symm r),u.eqv.trans r⟩

def part (A : Set X) (x : X) := (block u x).filter (· ∈ A)

/-- Lift the injection on each class to the sample indices. Two coincident
output addresses give the same input point, hence the same displacement. -/
theorem class_visits (A B : Set X) (n : ℕ) (F : Finset G) (x : X)
    (size : ∀ g : G, (part u A (g • x)).card ≤ n * (part u B (g • x)).card) :
    visits A F (· • x) ≤ n * visits B (D*F) (· • x) := by
  choose p hp using fun H : Finset X =>
    slots (H.filter (· ∈ A)) (H.filter (· ∈ B)) n
  let w (y : X) := p (block u y) y
  have target (g : G) (hg : g • x ∈ A) :
      (w (g • x)).1 < n ∧ (w (g • x)).2 ∈ B ∧
      ∃ d ∈ D, d • (g • x) = (w (g • x)).2 := by
    obtain ⟨lt,m⟩ := (hp _ (size g)).1 (g • x)
      (Finset.mem_filter.mpr ⟨(mem_block _ _ _).mpr (u.eqv.refl _),hg⟩)
    obtain ⟨a,b⟩ := Finset.mem_filter.mp m
    exact ⟨lt,b,u.moves _ _ ((mem_block _ _ _).mp a)⟩
  have ex (y : X) : ∃ d : G, (∃ a ∈ D, a • y = (w y).2) → d ∈ D ∧ d • y = (w y).2 := by
    by_cases h : ∃ a ∈ D, a • y = (w y).2
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨1,fun e => (h e).elim⟩
  choose d hd using ex
  let Q := (D*F).filter fun g => g • x ∈ B
  have eq : n * visits B (D*F) (· • x) = (Finset.range n ×ˢ Q).card := by
    rw [Finset.card_product,Finset.card_range]; rfl
  rw [eq]
  apply Finset.card_le_card_of_injOn (fun g : G => ((w (g • x)).1,d (g • x) * g))
  · intro g hg
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hg
    obtain ⟨lt,m,h⟩ := target g b
    obtain ⟨c,e⟩ := hd _ h
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr lt,Finset.mem_filter.mpr
      ⟨Finset.mem_mul.mpr ⟨_,c,_,a,rfl⟩,by rw [mul_smul,e]; exact m⟩⟩
  intro g hg l hl e
  have a := (Finset.mem_filter.mp hg).2
  have b := (Finset.mem_filter.mp hl).2
  obtain ⟨left,right⟩ := Prod.mk.inj e
  have same : w (g • x) = w (l • x) := by
    apply Prod.ext left
    rw [← (hd _ (target g a).2.2).2,← (hd _ (target l b).2.2).2,← mul_smul,← mul_smul,right]
  have mem (z : G) (h : z • x ∈ A) : (w (z • x)).2 ∈ block u (z • x) :=
    (Finset.mem_filter.mp ((hp _ (size z)).1 _
      (Finset.mem_filter.mpr ⟨(mem_block _ _ _).mpr (u.eqv.refl _),h⟩)).2).1
  have r : u.rel (g • x) (l • x) :=
    u.eqv.trans ((mem_block _ _ _).mp (mem g a))
      (u.eqv.symm ((mem_block _ _ _).mp (by rw [same]; exact mem l b)))
  have eqp : g • x = l • x := by
    unfold w at same
    rw [← same_block u r] at same
    exact (hp _ (size g)).2 (Finset.mem_filter.mpr ⟨(mem_block _ _ _).mpr (u.eqv.refl _),a⟩)
      (Finset.mem_filter.mpr ⟨(mem_block _ _ _).mpr r,b⟩) same
  rw [eqp] at right
  exact mul_left_cancel right

end SparseErrors.Tiles
