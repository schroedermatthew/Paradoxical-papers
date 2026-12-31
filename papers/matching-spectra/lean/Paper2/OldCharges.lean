import Paper2.OldCoordinates
import Paper2.StreamFilling
import Paper2.FiniteWindow
import Paper2.OldFragment
import Paper2.PushCharges

/-! §6.2. Solve (3) simultaneously in all coordinates. Every test has a
nonnegative rational witness. Use the single full-support reference
charge supplied by Graph.reference to correct all the requested values. -/
noncomputable section
open Classical
namespace Paper2.Rooted.Rows
open Filling

variable {d m : ℕ} {β γ δ : Type}

theorem supported [Finite β] (w : β → ℕ) (hd : 2 ≤ d) (hm : 0 < m) :
    (layered w hd hm).graph.Supported := by
  rintro U hU ⟨z,hz⟩
  obtain ⟨n,hn⟩ := Rules.window hU.2 hz
  obtain ⟨P,_,A,ha⟩ := Old.covering w hd hm
  obtain ⟨Q,_,B,q,b,on,l,hball,hp⟩ := A.realize_marked_ball ha z n
  obtain ⟨r,hr,hi,hp₀,he⟩ := B.support b on l n q U hp (by
    intro y hy ht
    refine hn y (fun v hv => ?_) (fun v hv j hj => ?_)
    · rw [hy]
      exact Prod.ext (hball v hv).1 (hball v hv).2.1
    · rw [ht v j hj (hball v hv).2.2.1]
      exact (hball v hv).2.2.2 j)
  exact ⟨r,hr,hi,hp₀,he⟩

abbrev Coordinates (d : ℕ) (g : δ → ℕ) :=
  {f : Fin d → δ → ℕ // ∑ j, f j = g}

theorem finite_coordinates [Finite δ] (g : δ → ℕ) : Finite (Coordinates d g) := by
  let f : Coordinates d g → Fin d → ∀ i, Fin (g i + 1) :=
    fun F j i => ⟨F.val j i,Nat.lt_succ_of_le (entry_le_total F.property j i)⟩
  exact Finite.of_injective f fun a b h => Subtype.ext (funext fun j => funext fun i =>
    congrArg (fun y => (y j i).val) h)

variable (hd : 2 ≤ d) (hm : 0 < m) (n : γ → ℕ) (g : δ → ℕ)
local notation "W" => Sum.elim n g
local notation "L" => layered W hd hm

/-- Both old spaces with a componentwise stream for stabilization.
Use true for the summand whose terminals are on the global left side. -/
theorem old_charges [Finite γ] [Finite δ] (hd' : 3 ≤ d) (first : Bool) :
    ∃ ν : Coordinates d g → Set ((L).rules.Full × Graph.Stream) → ℚ,
      (∀ i, Invariant (L).graph.streams.pairs (ν i)) ∧ Fills ν ∧
      (∀ i, ν i (L).graph.streams.leftᶜ - ν i (L).graph.streams.left = if first then 1 else 0) ∧
      ∀ i c z, ν i (Prod.fst ⁻¹' cell hd hm n g c z) =
        if first = true ∧ c = Fin.last d then occurrences i.val z else 0 := by
  have : Finite (Coordinates d g) := finite_coordinates g
  have : Nonempty (L).rules.Full := by
    let R := Row.initial d W ⟨0,by omega⟩
    obtain ⟨x,_⟩ := (L).rules.exists_full (L).extend (⟨none⟩,R) (fun _ => false)
    exact ⟨x⟩
  choose μ hc hi hs he using fun i : Coordinates d g =>
    coordinate_totals hd hm n g hd' i.val i.property
  let a (i : Coordinates d g) := if first then μ i else (0 : Set (L).rules.Full → ℚ)
  have ha : ∀ i, Invariant (L).graph.pairs (a i) := by
    intro i
    cases first
    · exact ⟨fun _ _ _ _ => (zero_add (0 : ℚ)),fun _ _ => rfl⟩
    · refine ⟨hc i,?_⟩
      intro t ht
      obtain ⟨k,hk,_,eq⟩ := ht
      rw [eq]
      exact hi i k _ hk
  obtain ⟨ν,hν,hfix,hfill⟩ := (L).graph.streams_fill (supported W hd hm) ha
  refine ⟨ν,hν,hfill,fun i => ?_,fun i c z => ?_⟩
  · change ν i (Prod.fst ⁻¹' (L).graph.leftᶜ) - ν i (Prod.fst ⁻¹' (L).graph.left) = _
    rw [hfix _ (L).graph.left_clopen.compl,hfix _ (L).graph.left_clopen]
    cases first
    · simp [a]
    · exact hs i
  · rw [hfix _ (cell_clopen hd hm n g c z)]
    cases first <;> simp [a,he]

end Paper2.Rooted.Rows
