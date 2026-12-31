import Paper2.CompletionColors
import Paper2.OldCharges

/-! Finite layout in §§7–8. Each letter stands for a clopen set. -/
noncomputable section
open Classical
namespace Paper2.Layout
open CompletionColors
variable {d t : ℕ} {g : Fin t → ℕ}

abbrev Class (d : ℕ) := {c : Fin (d+1) // c.val ≠ 2}
abbrev Box (g : Fin t → ℕ) := Set.Iic g
abbrev Cell (d : ℕ) (g : Fin t → ℕ) := Class d × Box g
abbrev Index (d : ℕ) (g : Fin t → ℕ) := Rooted.Rows.Coordinates d g

inductive Aux (d : ℕ) (g : Fin t → ℕ) where
  | r₀ (e : Cell d g)
  | r₁ (e : Cell d g)
  | j₀ (e : Cell d g)
  | j₁ (e : Cell d g)
  | p₀
  | p₁
  deriving DecidableEq, Fintype

inductive Site (d : ℕ) (g : Fin t → ℕ) where
  | old
  | end₀ (e : Cell d g)
  | end₁ (e : Cell d g)
  | aux (u : Aux d g)
  deriving DecidableEq, Fintype

inductive Map (d : ℕ) (g : Fin t → ℕ) where
  | terminal₀ (e : Cell d g)
  | terminal₁ (e : Cell d g)
  | link₀ (e : Cell d g) (i : Fin (d-2))
  | link₁ (e : Cell d g) (i : Fin (d-2))
  | alpha (e : Cell d g)
  | beta
  | gamma
  | extra (i : Fin (d-3))
  deriving DecidableEq, Fintype

def Aux.left : Aux d g → Prop
  | .r₀ _ | .j₀ _ | .p₀ => True
  | _ => False

def Aux.mass (k : Index d g) : Aux d g → ℚ
  | .r₁ e | .j₀ e => if e.1.val = Fin.last d then occurrences k.val e.2.val else 0
  | .p₀ | .p₁ => d
  | _ => 0

def Site.region : Site d g → Region d
  | .old => .old
  | .end₀ e | .end₁ e => .terminal e.1.val
  | .aux (.r₀ e) => .r₀ e.1.val
  | .aux (.r₁ e) => .r₁ e.1.val
  | .aux (.j₀ e) => .j₀ e.1.val
  | .aux (.j₁ e) => .j₁ e.1.val false
  | .aux .p₀ => .p₀
  | .aux .p₁ => .p₁

def Site.z : Site d g → Fin t → ℕ
  | .end₀ e | .end₁ e | .aux (.r₀ e) | .aux (.r₁ e)
  | .aux (.j₀ e) | .aux (.j₁ e) => e.2.val
  | _ => 0

def Map.source : Map d g → Site d g → Prop
  | .terminal₀ e, x => x = .end₀ e
  | .terminal₁ e, x => x = .aux (.r₀ e)
  | .link₀ e _, x => x = .aux (.j₀ e)
  | .link₁ e _, x => x = .aux (.r₀ e)
  | .alpha e, .aux (.r₀ u) => u.1 = e.1 ∧ e.2.val = 0
  | .alpha e, x => x = .aux (.j₀ e)
  | .beta, x => x = .aux .p₀
  | .gamma, .aux (.j₀ _) => True
  | .gamma, _ => False
  | .extra _, x => x = .aux .p₀

def Map.target : Map d g → Site d g → Prop
  | .terminal₀ e, x => x = .aux (.r₁ e)
  | .terminal₁ e, x => x = .end₁ e
  | .link₀ e _, x => x = .aux (.r₁ e)
  | .link₁ e _, x => x = .aux (.j₁ e)
  | .alpha e, x => x = .aux (.j₁ e)
  | .beta, .aux (.r₁ _) | .beta, .aux (.j₁ _) => True
  | .beta, _ => False
  | .gamma, x | .extra _, x => x = .aux .p₁

def Map.weight (k : Index d g) : Map d g → ℚ
  | .alpha e => Aux.mass k (.j₀ e)
  | _ => 0

def Map.role : Map d g → Role d
  | .terminal₀ _ | .terminal₁ _ => .terminal
  | .link₀ _ i | .link₁ _ i => .link i
  | .alpha _ => .alpha
  | .beta => .beta
  | .gamma => .gamma
  | .extra i => .central ⟨i.val + 2,by omega⟩

abbrev Name (d : ℕ) (g : Fin t → ℕ) := (Fin (d+1) ⊕ Bool) ⊕ Map d g

def role (hd : 3 ≤ d) : Name d g → Role d
  | .inl (.inl i) => .old i
  | .inl (.inr b) => .central ⟨if b then 1 else 0, by split <;> omega⟩
  | .inr a => a.role

def incident (s : Site d g) (u : Finset (Color d)) : Name d g → Prop
  | .inl (.inl i) => i ∈ u
  | .inl (.inr _) => s = .aux .p₀ ∨ s = .aux .p₁
  | .inr a => a.source s ∨ a.target s

end Paper2.Layout
