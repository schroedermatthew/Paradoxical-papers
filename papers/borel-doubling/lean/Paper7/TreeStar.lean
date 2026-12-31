import Paper2.RootedJoin
import Paper7.ArrayExample
import Paper7.Ranks
import Paper7.ThresholdMedian

/-! # Paper 7, §3.1. Directed stars and their extensions

We specialize Paper 2's finite-star construction. Its bipartite
coordinate and free bit will both be forgotten. -/

noncomputable section
open Paper2.Rooted Paper7.Threshold Set Function

namespace Paper7.TreeGame
variable {n : ℕ}

structure Star (n : ℕ) where
  inc : Finset (Palette n)
  out : Finset (Palette n)
  sizeIn : inc.card = n
  sizeOut : out.card = n+1
  sep : Disjoint inc out

instance : Finite (Star n) := Finite.of_injective (fun s : Star n => (s.inc,s.out)) (by
  rintro ⟨a,b,_,_,_⟩ ⟨c,d,_,_,_⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rfl)

instance : TopologicalSpace (Star n) := ⊥
instance : DiscreteTopology (Star n) := ⟨rfl⟩
instance : MeasurableSpace (Star n) := ⊤
instance : MeasurableSingletonClass (Star n) := ⟨fun _ => trivial⟩
instance : BorelSpace (Star n) := ⟨borel_eq_top_of_discrete.symm⟩

def Star.has (s : Star n) (c : Palette n) : Prop := c ∈ s.inc ∨ c ∈ s.out

theorem Star.unique (s : Star n) {c : Palette n} (hi : c ∈ s.inc) (ho : c ∈ s.out) :
    False := Finset.disjoint_left.mp s.sep hi ho

def Opp (s : Star n) (c : Palette n) (t : Star n) : Prop :=
  (c ∈ s.out ∧ c ∈ t.inc) ∨ (c ∈ s.inc ∧ c ∈ t.out)

theorem Opp.flip {s t : Star n} {c} (h : Opp s c t) : Opp t c s :=
  h.elim (fun e => .inr e.symm) (fun e => .inl e.symm)

def D (n : ℕ) : Rules (Palette n) (Star n × Bool) (4*n+1) where
  has s c := s.1.has c
  side := Prod.snd
  allowed s c t := Opp s.1 c t.1
  bound s := by
    simpa only [Palette,Nat.card_fin] using Set.ncard_le_card {c : Palette n | s.1.has c}

theorem endpoints [NeZero n] (c : Palette n) :
    (∃ s : Star n, c ∈ s.out) ∧ ∃ t : Star n, c ∈ t.inc := by
  have hn := NeZero.ne n
  constructor
  · obtain ⟨a,b,ha,hb,hd,ca,cb,_⟩ := select_pools 0 0 {c} (a := n) (b := n) (by simp; omega)
    simp only [Finset.disjoint_singleton_left] at ca cb
    exact ⟨⟨a,insert c b,ha,by simp [cb,hb],Finset.disjoint_insert_right.mpr ⟨ca,hd⟩⟩,
      Finset.mem_insert_self _ _⟩
  · obtain ⟨a,b,ha,hb,hd,ca,cb,_⟩ := select_pools 0 0 {c} (a := n-1) (b := n+1) (by simp; omega)
    simp only [Finset.disjoint_singleton_left] at ca cb
    exact ⟨⟨insert c a,b,by rw [Finset.card_insert_of_notMem ca,ha]; omega,hb,
      Finset.disjoint_insert_left.mpr ⟨cb,hd⟩⟩,Finset.mem_insert_self _ _⟩

theorem fits {s t : Star n} {c} {b r : Bool} (e : Opp s c t) (h : r ≠ b) :
    (D n).Fits (s,b) c (t,r) := by
  refine ⟨?_,?_,h,e,e.flip⟩
  · exact e.elim (fun h => .inr h.1) (fun h => .inl h.1)
  · exact e.elim (fun h => .inl h.2) (fun h => .inr h.2)

variable [NeZero n]

theorem extend (n : ℕ) [NeZero n] : (D n).Extendible := by
  rintro ⟨s,b⟩ c (h | h)
  · obtain ⟨t,ht⟩ := (endpoints c).1
    exact ⟨(t,!b),fits (.inr ⟨h,ht⟩) (by simp)⟩
  · obtain ⟨t,ht⟩ := (endpoints c).2
    exact ⟨(t,!b),fits (.inl ⟨h,ht⟩) (by simp)⟩

/-- A game is indexed solely by its color. The source has the arrow
pointing out, the target has it pointing in. -/
def E (n : ℕ) [NeZero n] : (D n).Kinds (Palette n) where
  tag c := c
  src c := {s | c ∈ s.1.out ∧ s.2 = false}
  tgt c := {s | c ∈ s.1.inc ∧ s.2 = true}
  src_exists c := by
    obtain ⟨s,h⟩ := (endpoints c).1
    exact ⟨(s,false),h,rfl⟩
  tgt_exists c := by
    obtain ⟨s,h⟩ := (endpoints c).2
    exact ⟨(s,true),h,rfl⟩
  compatible c s t hs ht := fits (.inl ⟨hs.1,ht.1⟩) (by rw [ht.2,hs.2]; decide)
  side _ _ h := h.2

end Paper7.TreeGame
