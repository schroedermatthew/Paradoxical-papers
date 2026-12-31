import Paper9.CutSlots
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.OfMap

/-! §2.2. Vacancies in each orbit. Small orbits are handled by counting all copies. Large orbits have the extra slot everywhere. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} 

def cell (G : Type) [Group G] [MulAction G X] (A : Set X) (x : X) :=
  {y | y ∈ A ∧ ∃ g : G, g • y = x}

variable (p : Packing G A B (Fin (n+1)) (Fin n)) (x : X)

def vacant := {z : cell G B x × Fin (n+1) | ¬used p z.1.val z.2}

def filled (t : cell G A x × Fin (n+1)) : cell G B x × Fin (n+1) :=
  let a := p.step t.2 t.1.val
  ⟨⟨a.1 • t.1.val,p.into _ _ t.1.property.1,by
    obtain ⟨g,h⟩ := t.1.property.2
    exact ⟨g*a.1⁻¹,by rw [mul_smul,inv_smul_smul,h]⟩⟩, a.2.castSucc⟩

lemma filled_inj : Function.Injective (filled p x) := by
  rintro ⟨y,i⟩ ⟨z,j⟩ h
  obtain ⟨rfl,e⟩ := p.inj i j y z y.property.1 z.property.1
    (Fin.castSucc_inj.mp (congrArg Prod.snd h))
    (congrArg (fun k => k.1.val) h)
  exact Prod.ext (Subtype.ext e) rfl

lemma filled_surj :
    Function.Surjective (Sum.elim (filled p x) (Subtype.val : vacant p x → _)) := by
  rintro ⟨y,i⟩
  by_cases h : used p y.val i
  · obtain ⟨j,u,hu,e,he⟩ := h
    obtain ⟨a,ha⟩ := y.property.2
    have hc : u ∈ cell G A x := ⟨hu,a*(p.step j u).1,by rw [mul_smul,he,ha]⟩
    exact ⟨Sum.inl (⟨u,hc⟩,j),Prod.ext (Subtype.ext he) e⟩
  exact ⟨Sum.inr ⟨(y,i),h⟩,rfl⟩

lemma room (hx : x ∈ B) : Nonempty (Fin (n+1) ↪ vacant p x) := by
  by_cases hi : Infinite (vacant p x)
  · exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding _)⟩
  let : Finite (vacant p x) := Finite.of_not_infinite hi
  let : Finite (cell G B x) := Finite.of_injective
    (fun y : cell G B x => (⟨(y,Fin.last n),last_unused p y.val⟩ : vacant p x))
    (fun _ _ h => congrArg (fun t => t.val.1) h)
  let : Finite (cell G A x × Fin (n+1)) := Finite.of_injective _ (filled_inj p x)
  let : Finite (cell G A x) := Finite.of_injective
    (fun y : cell G A x => (y,Fin.last n)) (fun _ _ h => congrArg Prod.fst h)
  let : Fintype (cell G A x) := Fintype.ofFinite _
  let : Fintype (cell G B x) := Fintype.ofFinite _
  let : Fintype (vacant p x) := Fintype.ofFinite _
  let y : cell G B x := ⟨x,hx,1,one_smul _ _⟩
  have strict := Fintype.card_lt_of_injective_of_notMem _ (filled_inj p x)
    (b := (y,Fin.last n)) (by
      rintro ⟨t,h⟩
      exact Fin.castSucc_ne_last _ (congrArg Prod.snd h))
  have le := Fintype.card_le_of_surjective _ (filled_surj p x)
  rw [Fintype.card_sum] at le
  simp only [Fintype.card_prod,Fintype.card_fin] at le strict
  have h := Nat.mul_lt_mul_right (Nat.succ_pos n) |>.mp strict
  have hd := Nat.mul_le_mul_right (n+1) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hd
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  exact Nat.le_of_add_le_add_left (hd.trans le)

end Paper9.Cut
