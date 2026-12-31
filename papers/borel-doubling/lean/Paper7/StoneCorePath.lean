import Paper7.StoneAugmentBase

/-! # A finite core bounds the length of an augmenting walk

Follow available internal ports, going backwards against assigned choices.
A newly encountered occupied port cannot lead to a visited vertex because
that vertex already points farther back. This is the degree-two case of
the finite-core argument in Glasner and Liu, Proposition 3.3.
-/
open Classical
namespace Paper7.Stone.Ports
variable {V : Type} [TopologicalSpace V] (P : Ports V)

theorem core_path {s : V → Option (Fin 3)} (_vs : P.Valid s) {x : V} (hx : s x = none)
    (S : Finset V) (hxS : x ∈ S)
    (hs : ∀ y ∈ S, ∃ i j : Fin 3, i ≠ j ∧ P.link y i = true ∧ P.dst y i ∈ S ∧
      P.link y j = true ∧ P.dst y j ∈ S) :
    ∃ d ≤ S.card, ∃ b, P.Way s b d x := by
  suffices aux : ∀ (n : ℕ) (T : Finset V) (y : V), T ⊆ S → y ∈ S → y ∉ T →
      S.card ≤ T.card + n →
      (∀ z ∈ T, ∀ i, s z = some i → P.dst z i ∈ T) →
      (∀ i, s y = some i → P.dst y i ∈ T) → ∃ d ≤ n, ∃ b, P.Way s b d y by
    exact aux _ ∅ x (Finset.empty_subset _) hxS (by simp) (by simp) (by simp) (by simp [hx])
  intro n
  induction n with
  | zero =>
    intro T y sub hy fresh size _ _
    have lt := Finset.card_lt_card (show T ⊂ S from ⟨sub,fun h => fresh (h hy)⟩)
    omega
  | succ n ih =>
    intro T y sub hy fresh size closed prev
    obtain ⟨i,j,ne,li,mi,lj,mj⟩ := hs y hy
    obtain ⟨a,ha,la,ma⟩ : ∃ a, s y ≠ some a ∧ P.link y a = true ∧ P.dst y a ∈ S := by
      by_cases e : s y = some i
      · exact ⟨j,fun h => ne (Option.some.inj (e.symm.trans h)),lj,mj⟩
      · exact ⟨i,e,li,mi⟩
    by_cases h : P.Taken s y a
    · have back : ∀ i, s (P.dst y a) = some i → P.dst (P.dst y a) i = y := by
        intro i hi
        rw [← Option.some.inj (h.2.symm.trans hi),P.back y a la]
      have new : P.dst y a ∉ insert y T := by
        intro hn
        rcases Finset.mem_insert.mp hn with eq | old
        · apply fresh
          have k := h.2
          rw [eq] at k
          have v := prev _ k
          have d := P.back y a la
          rw [eq] at d
          exact d ▸ v
        · exact fresh ((P.back y a la) ▸ closed _ old _ h.2)
      obtain ⟨d,hd,b,hb⟩ := ih (insert y T) (P.dst y a) (Finset.insert_subset hy sub)
        ma new (by rw [Finset.card_insert_of_notMem fresh]; omega)
        (by
          intro z hz i hi
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_insert_of_mem (prev i hi)
          · exact Finset.mem_insert_of_mem (closed _ hz i hi))
        (by intro i hi; rw [back i hi]; exact Finset.mem_insert_self _ _)
      exact ⟨d+1,Nat.succ_le_succ hd,b,by rw [Way]; exact ⟨a,ha,h,hb⟩⟩
    · exact ⟨0,Nat.zero_le _,P.bit y a,by rw [Way]; exact ⟨a,ha,h,rfl⟩⟩

end Paper7.Stone.Ports
