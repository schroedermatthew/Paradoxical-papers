import LampDimension.Descriptions

/-! §3. Tickets at a point are numbered from zero up to its multiplicity. -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m h r s H : ℕ}

variable {X : Type} [MulAction W X] {A B : Finset (Frame m)}

def land (x : X) (j : Frame m) := act j • x

def weight (A : Finset (Frame m)) (x y : X) :=
  (A.filter fun j => land x j = y).card

def labels (H n : ℕ) := univ.filter (fun i : Fin H => i.val < n)

def tickets (H : ℕ) (A : Finset (Frame m)) (x : X) : Finset (X × Fin H) :=
  (A.image (land x)).biUnion fun y => ({y} : Finset X) ×ˢ labels H (weight A x y)

theorem has_land {x y : X} (pos : 0 < weight A x y) :
    ∃ j ∈ A, land x j = y := by
  obtain ⟨j,h⟩ := card_pos.mp pos
  exact ⟨j,mem_filter.mp h⟩

theorem mem_tickets {x : X} {z : X × Fin H} :
    z ∈ tickets H A x ↔ z.2.val < weight A x z.1 := by
  constructor
  · intro h
    obtain ⟨y,_,h⟩ := mem_biUnion.mp h
    obtain ⟨a,b⟩ := mem_product.mp h
    rw [mem_singleton] at a
    rw [a]; exact (mem_filter.mp b).2
  intro h
  refine mem_biUnion.mpr ⟨z.1,mem_image.mpr (has_land (Nat.zero_le _ |>.trans_lt h)),?_⟩
  exact mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem labels_card {n : ℕ} (le : n ≤ H) : (labels H n).card = n := by
  refine Eq.trans (b := (range n).card) ?_ (card_range _)
  refine card_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
    (fun _ _ _ _ he => Fin.ext he) ?_
  intro i hi
  have lt := mem_range.mp hi
  exact ⟨⟨i,lt.trans_le le⟩,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩

theorem tickets_card (x : X) (le : A.card ≤ H) : (tickets H A x).card = A.card := by
  rw [tickets,card_biUnion]
  · have b (y) : weight A x y ≤ H := (card_filter_le _ _).trans le
    simp_rw [card_product,card_singleton,one_mul,labels_card (b _)]
    unfold weight
    refine (sum_card_fiberwise_eq_card_filter A (A.image (land x)) (land x)).trans ?_
    rw [filter_true_of_mem]
    exact fun i hi => mem_image_of_mem _ hi
  intro i _ j _ ne
  refine disjoint_left.mpr (fun z u v => ne ?_)
  exact (mem_singleton.mp (mem_product.mp u).1).symm.trans
    (mem_singleton.mp (mem_product.mp v).1)

end LampDimension.Routes
