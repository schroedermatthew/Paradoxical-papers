import ExceptionalSets.Script
import ExceptionalSets.Protect
import ExceptionalSets.StageCost

/-! # §4.1. All four choices of paths, simultaneously at every scale -/

noncomputable section
open Set
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {T : Pair p} {P : Program p}
variable {s k : ℕ} {D : ℤ_[p] → ℤ_[p] → Prop} {f g : ℤ_[p] → ℤ_[p]}

variable {β : ℤ_[p]ˣ} {c i : ℕ}

/-- A concrete level of the construction. Both maps specify a single
word for each residue ball rather than just an endpoint. -/
structure Level (T : Pair p) (β : ℤ_[p]ˣ) (c i : ℕ) where
  d : ℤ_[p]
  nz : d ≠ 0
  valuation : d.valuation = stage c i
  f : ℤ_[p] → ℤ_[p]
  piece : Piece (stage c i) f β
  g : ℤ_[p] → ℤ_[p]
  back : Function.RightInverse g f
  A : Script T (stage c i) (budget p c i) (fun x => x+d)
  B : Script T (stage c i) (budget p c i) f

namespace Level
variable (L : Level T β c i)

/-- The first bit selects A or B. The second selects forward or reverse. -/
def endpoint : Bool → Bool → ℤ_[p] → ℤ_[p]
  | false,false => fun x => x + L.d
  | true,false => L.f
  | false,true => fun x => x - L.d
  | true,true => L.g

def path : (b r : Bool) → Script T (stage c i) (budget p c i) (L.endpoint b r)
  | false,false => L.A
  | true,false => L.B
  | false,true => L.A.reverse (g := fun x => x-L.d) (fun x => sub_add_cancel x _)
  | true,true => L.B.reverse L.back

theorem inverse (b r : Bool) (x : ℤ_[p]) :
    L.endpoint b (!r) (L.endpoint b r x) = x := by
  cases b <;> cases r
  · exact add_sub_cancel_right x _
  · exact sub_add_cancel x _
  · exact L.B.metric.injective (L.back _)
  · exact L.back _

theorem bijective (b r : Bool) : Function.Bijective (L.endpoint b r) :=
  ⟨(L.path b r).metric.injective,fun y => ⟨L.endpoint b (!r) y,by
    simpa using L.inverse b (!r) y⟩⟩

theorem onto_ball (x : ℤ_[p]) :
    L.f '' ball (stage c i) x = ball (stage c i) x := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [← same_ball hz]
    exact L.piece.1 z
  · intro hy
    obtain ⟨z,rfl⟩ := L.piece.onto y
    refine ⟨z,?_,rfl⟩
    rw [← same_ball hy,same_ball (L.piece.1 z)]
    exact rfl

/-- What the next scale is allowed to concatenate. -/
def program := pieces L.A.word L.B.word

theorem record : Layer T β c i (fun _ _ => True) L.program :=
  ⟨fun _ _ _ _ _ => trivial,L.d,L.f,L.nz,L.valuation,L.piece,
    L.A.as_move (fun x => Assembled.left x),L.B.as_move (fun x => Assembled.right x)⟩

theorem accept (ha : ∀ x, P.accepts ((L.A.word x).edges x))
    (hb : ∀ x, P.accepts ((L.B.word x).edges x)) (b r : Bool) (x : ℤ_[p]) :
    P.accepts (((L.path b r).word x).edges x) := by
  cases b <;> cases r
  · exact ha x
  · rw [path,Script.reverse_edges]
    exact P.reverse (ha _)
  · exact hb x
  · change P.accepts (((L.B.reverse L.back).word x).edges x)
    rw [Script.reverse_edges]
    exact P.reverse (hb _)

end Level

theorem Layer.choose_level (h : Layer T β c i D P) :
    ∃ L : Level T β c i, ∀ b r x, P.accepts (((L.path b r).word x).edges x) := by
  obtain ⟨_,d,f,nz,val,piece,a,b⟩ := h
  obtain ⟨g,bk⟩ := piece.onto.hasRightInverse
  obtain ⟨A,hA⟩ := a.choose_script
  obtain ⟨B,hB⟩ := b.choose_script
  let L : Level T β c i := ⟨d,nz,val,f,piece,g,bk,A,B⟩
  exact ⟨L,L.accept hA hB⟩

/-- The recursion chooses a single family for all scales. Each next-level
ordered edge list is a concatenation of earlier lists or their reverses. -/
theorem coherent (u : ℤ_[p]ˣ) (b : ℤ_[p]) (near : β.val ∈ ball 2 1)
    (ord : ∀ n : ℕ, 0 < n → β^n ≠ 1) (cv : (β.val-1).valuation = c) :
    ∃ L : ∀ j, Level (normalized u β b) β c j, ∀ i t r x,
      Assembled (L i).A.word (L i).B.word ((((L (i+1)).path t r).word x).edges x) := by
  obtain ⟨start,_⟩ := (first_layer u β b c).choose_level
  have step (j) (a : Level (normalized u β b) β c j) :=
    (a.record.next near ord cv).choose_level
  let L : ∀ j, Level (normalized u β b) β c j :=
    Nat.rec (motive := fun j => Level (normalized u β b) β c j)
      start (fun j a => (step j a).choose)
  exact ⟨L,fun j => (step j (L j)).choose_spec⟩

end ExceptionalSets
