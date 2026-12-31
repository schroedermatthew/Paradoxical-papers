import Paper11.StageOne

/-!
# Paper 11: the graph of stage 1 is a forest (Section 7.4)

Without the edges at the terminals the graph falls into the old trees, the edges between `R` and `J`, the lines of `S` and the lines of the layers. The edges at
the terminals hang a path of length two on each terminal.
-/

namespace Paper11

open Set Function Paper3 PartialForests BlockTreeSpec Charges Topology

namespace Frame

variable {p : Par} (S : Frame p)

/-- The names of the edges at the terminals. -/
def isTerm : Set (N1 p) := {n | ∃ i, n = .term i}

theorem perm_pow {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ) (x : X) : (f.toEquiv ^ n : Equiv.Perm X) x = f^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, iterate_succ_apply]; exact ih (f x)

/-- The color of an old edge. -/
def oldCol (p : Par) (i : Bool) : N1 p → (p.kind i).Col
  | .old _ c => (c : Fin (p.d + 1))
  | _ => (0 : Fin (p.d + 1))

/-- The number of an edge between two copies. -/
def bitOf : N1 p → Bool
  | .ss b => b
  | .kk b => b
  | _ => false

theorem forestOn_old (i : Bool) : (S.one.only isTermᶜ).ForestOn (range (S.old i)) := by
  refine Sys.forestOn_range (Kind.forest_sys (K := p.kind i)) (S.emb_old i).inj (fun z => Kind.forget z.1) (oldCol p i) ?_ ?_
  · intro n m z hn hm hnm
    by_cases h1 : n ∈ (isTermᶜ : Set (N1 p))
    · by_cases h2 : m ∈ (isTermᶜ : Set (N1 p))
      · rw [Sys.only_act h1, act_old] at hn
        rw [Sys.only_act h2, act_old] at hm
        rcases hn with ⟨c, rfl, -⟩ | ⟨rfl, -⟩
        · rcases hm with ⟨c', rfl, -⟩ | ⟨rfl, -⟩
          · exact congrArg (N1.old i) hnm
          · exact absurd ⟨i, rfl⟩ h2
        · exact absurd ⟨i, rfl⟩ h1
      · rw [Sys.only_act_of_notMem h2] at hm; exact hm.elim
    · rw [Sys.only_act_of_notMem h1] at hn; exact hn.elim
  · intro n z hn
    by_cases h1 : n ∈ (isTermᶜ : Set (N1 p))
    · rw [Sys.only_act h1, act_old] at hn
      rcases hn with ⟨c, rfl, h2⟩ | ⟨rfl, -⟩
      · refine ⟨h2, (Kind.turnFun c z.1, z.2), ?_, Kind.forget_turnFun c z.1⟩
        rw [Sys.only_t h1]; exact S.one_old i c z.1 z.2
      · exact absurd ⟨i, rfl⟩ h1
    · rw [Sys.only_act_of_notMem h1] at hn; exact hn.elim

theorem forestOn_xx (i : Bool) : (S.one.only isTermᶜ).ForestOn (range fun z : Bool × p.Th i × S.B.P => S.xx i z.1 z.2) := by
  have he : Injective fun z : Bool × p.Th i × S.B.P => S.xx i z.1 z.2 := fun ⟨s, z⟩ ⟨s', z'⟩ h => by
    have h1 : Pc.xx i s = Pc.xx i s' := congrArg Sigma.fst h
    cases h1
    exact Prod.ext rfl ((S.emb_xx i s).inj h)
  have hact : ∀ n (z : Bool × p.Th i × S.B.P), S.xx i z.1 z.2 ∈ (S.one.only isTermᶜ).act n → n = .rj i ∧ n ∈ (isTermᶜ : Set (N1 p)) := fun n z hn => by
    by_cases h1 : n ∈ (isTermᶜ : Set (N1 p))
    · rw [Sys.only_act h1, act_xx] at hn
      rcases hn with ⟨rfl, -⟩ | rfl
      · exact absurd ⟨i, rfl⟩ h1
      · exact ⟨rfl, h1⟩
    · rw [Sys.only_act_of_notMem h1] at hn; exact hn.elim
  refine Sys.forestOn_range Sys.forest_flip he Prod.fst (fun _ => ()) ?_ ?_
  · intro n m z hn hm _
    rw [(hact n z hn).1, (hact m z hm).1]
  · rintro n ⟨s, z⟩ hn
    obtain ⟨rfl, h1⟩ := hact n _ hn
    refine ⟨mem_univ _, (!s, z), ?_, rfl⟩
    rw [Sys.only_t h1]
    by_cases h : s = i
    · subst h
      change S.one.t (.rj s) (S.xx s s z) = S.xx s (!s) z
      exact S.one_rj' s z
    · obtain rfl : s = !i := Bool.eq_not.2 h
      change S.one.t (.rj i) (S.xx i (!i) z) = S.xx i (!!i) z
      rw [Bool.not_not]; exact S.one_rj i z

theorem step_pow (n : ℕ) (x : SSpace S.B (p.Qu false)) (hn : 0 < n) : ((SSpace.step S.B (p.Qu false)).toEquiv ^ n : Equiv.Perm _) x ≠ x := fun h =>
  SSpace.no_periodic x hn ((perm_pow (SSpace.step S.B (p.Qu false)) n x).symm.trans h)

theorem forestOn_ss : (S.one.only isTermᶜ).ForestOn (range fun z : Bool × SSpace S.B (p.Qu false) => S.ss z.1 z.2) := by
  have he : Injective fun z : Bool × SSpace S.B (p.Qu false) => S.ss z.1 z.2 := fun ⟨s, z⟩ ⟨s', z'⟩ h => by
    have h1 : Pc.ss s = Pc.ss s' := congrArg Sigma.fst h
    cases h1
    exact Prod.ext rfl ((S.emb_ss s).inj h)
  have hact : ∀ n (z : Bool × SSpace S.B (p.Qu false)), S.ss z.1 z.2 ∈ (S.one.only isTermᶜ).act n → (∃ b, n = .ss b) ∧ n ∈ (isTermᶜ : Set (N1 p)) :=
    fun n z hn => by
      by_cases h1 : n ∈ (isTermᶜ : Set (N1 p))
      · rw [Sys.only_act h1, act_ss] at hn; exact ⟨hn, h1⟩
      · rw [Sys.only_act_of_notMem h1] at hn; exact hn.elim
  refine Sys.forestOn_range (forest_lines (SSpace.step S.B (p.Qu false)).toEquiv S.step_pow) he id bitOf ?_ ?_
  · intro n m z hn hm hnm
    obtain ⟨b, rfl⟩ := (hact n z hn).1
    obtain ⟨b', rfl⟩ := (hact m z hm).1
    exact congrArg N1.ss hnm
  · rintro n ⟨s, z⟩ hn
    obtain ⟨⟨b, rfl⟩, h1⟩ := hact n _ hn
    refine ⟨mem_univ _, (lines (SSpace.step S.B (p.Qu false)).toEquiv).t b (s, z), ?_, rfl⟩
    rw [Sys.only_t h1]
    cases s <;> cases b
    · exact S.one_ss false z
    · exact S.one_ss true z
    · exact S.one_ss' false z
    · exact S.one_ss' true z

theorem forestOn_kk : (S.one.only isTermᶜ).ForestOn (range fun z : Bool × Fin (S.L + 1) × S.B.P => S.kk z.1 z.2) := by
  have he : Injective fun z : Bool × Fin (S.L + 1) × S.B.P => S.kk z.1 z.2 := fun ⟨s, z⟩ ⟨s', z'⟩ h => by
    have h1 : Pc.kk s = Pc.kk s' := congrArg Sigma.fst h
    cases h1
    exact Prod.ext rfl ((S.emb_kk s).inj h)
  have hact : ∀ n (z : Bool × Fin (S.L + 1) × S.B.P), S.kk z.1 z.2 ∈ (S.one.only isTermᶜ).act n → (∃ b, n = .kk b) ∧ n ∈ (isTermᶜ : Set (N1 p)) :=
    fun n z hn => by
      by_cases h1 : n ∈ (isTermᶜ : Set (N1 p))
      · rw [Sys.only_act h1, act_kk] at hn; exact ⟨hn, h1⟩
      · rw [Sys.only_act_of_notMem h1] at hn; exact hn.elim
  refine Sys.forestOn_range (forest_lines S.turnK.toEquiv fun n x hn => ?_) he id bitOf ?_ ?_
  · rw [perm_pow]; exact S.turnK_no_periodic x hn
  · intro n m z hn hm hnm
    obtain ⟨b, rfl⟩ := (hact n z hn).1
    obtain ⟨b', rfl⟩ := (hact m z hm).1
    exact congrArg N1.kk hnm
  · rintro n ⟨s, z⟩ hn
    obtain ⟨⟨b, rfl⟩, h1⟩ := hact n _ hn
    refine ⟨mem_univ _, (lines S.turnK.toEquiv).t b (s, z), ?_, rfl⟩
    rw [Sys.only_t h1]
    cases s <;> cases b
    · exact S.one_kk false z
    · exact S.one_kk true z
    · exact S.one_kk' false z
    · exact S.one_kk' true z

/-- Without the edges at the terminals. -/
theorem forest_one_aux : (S.one.only isTermᶜ).Forest := by
  refine Sys.forest_of_cover (ι := (Bool ⊕ Bool) ⊕ Bool) (fun
    | .inl (.inl i) => range (S.old i)
    | .inl (.inr i) => range fun z : Bool × p.Th i × S.B.P => S.xx i z.1 z.2
    | .inr false => range fun z : Bool × SSpace S.B (p.Qu false) => S.ss z.1 z.2
    | .inr true => range fun z : Bool × Fin (S.L + 1) × S.B.P => S.kk z.1 z.2) (fun y => ?_) ?_
  · rcases S.cases_Y y with ⟨i, q, rfl⟩ | ⟨i, s, q, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, w, rfl⟩
    · exact ⟨.inl (.inl i), q, rfl⟩
    · exact ⟨.inl (.inr i), (s, q), rfl⟩
    · exact ⟨.inr false, (s, u), rfl⟩
    · exact ⟨.inr true, (s, w), rfl⟩
  · rintro ((i | i) | (_ | _))
    · exact S.forestOn_old i
    · exact S.forestOn_xx i
    · exact S.forestOn_ss
    · exact S.forestOn_kk

/-- The position in the copies of the terminals. -/
def copyAt : S.Y → Option (Σ i, p.Th i × S.B.P)
  | ⟨.xx i _, z⟩ => some ⟨i, z⟩
  | _ => none

/-- **Stage 1.** The graph is a forest. -/
theorem forest_one : S.one.Forest := by
  refine Sys.Forest.attach (S := isTerm) (L := {y | S.copyAt y ≠ none}) S.copyAt S.forest_one_aux ?_ ?_ ?_ ?_
  · intro n hn y hy
    rcases S.cases_Y y with ⟨i, q, rfl⟩ | ⟨i, s, q, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, w, rfl⟩
    · rcases S.act_old.1 hy with ⟨c, rfl, -⟩ | ⟨rfl, -⟩
      · rw [show q = (q.1, q.2) from rfl, one_old]; rfl
      · exact absurd ⟨i, rfl⟩ hn
    · rcases S.act_xx.1 hy with ⟨rfl, -⟩ | rfl
      · exact absurd ⟨i, rfl⟩ hn
      · by_cases h : s = i
        · subst h; rw [one_rj']; simp [copyAt, xx]
        · obtain rfl : s = !i := Bool.eq_not.2 h
          rw [one_rj]; simp [copyAt, xx]
    · obtain ⟨b, rfl⟩ := S.act_ss.1 hy
      cases s
      · rw [one_ss]; rfl
      · rw [one_ss']; rfl
    · obtain ⟨b, rfl⟩ := S.act_kk.1 hy
      cases s
      · rw [one_kk]; rfl
      · rw [one_kk']; rfl
  · intro n hn y hy _
    rcases S.cases_Y y with ⟨i, q, rfl⟩ | ⟨i, s, q, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, w, rfl⟩
    · rcases S.act_old.1 hy with ⟨c, rfl, -⟩ | ⟨rfl, -⟩
      · rw [show q = (q.1, q.2) from rfl, one_old]; rfl
      · exact absurd ⟨i, rfl⟩ hn
    · rcases S.act_xx.1 hy with ⟨rfl, -⟩ | rfl
      · exact absurd ⟨i, rfl⟩ hn
      · by_cases h : s = i
        · subst h; rw [one_rj']; rfl
        · obtain rfl : s = !i := Bool.eq_not.2 h
          rw [one_rj]; rfl
    · obtain ⟨b, rfl⟩ := S.act_ss.1 hy
      cases s
      · rw [one_ss]; rfl
      · rw [one_ss']; rfl
    · obtain ⟨b, rfl⟩ := S.act_kk.1 hy
      cases s
      · rw [one_kk]; rfl
      · rw [one_kk']; rfl
  · rintro n ⟨i, rfl⟩ y (⟨⟨q, x⟩, rfl⟩ | ⟨⟨q, x⟩, rfl⟩)
    · rw [show (S.old i ∘ S.incl i) (q, x) = S.old i (q.1, x) from rfl, one_term]; simp [copyAt, xx, old]
    · rw [one_term']; simp [copyAt, xx, old]
  · rintro n ⟨i, rfl⟩ m ⟨j, rfl⟩ y hy y' hy' hyL hyL' h
    have h1 : ∀ k, ∀ x ∈ S.one.act (.term k), S.copyAt x ≠ none → ∃ z, x = S.xx k (!k) z := by
      rintro k x (⟨z, rfl⟩ | ⟨z, rfl⟩) h
      · exact absurd rfl h
      · exact ⟨z, rfl⟩
    obtain ⟨z, rfl⟩ := h1 i y hy hyL
    obtain ⟨z', rfl⟩ := h1 j y' hy' hyL'
    have h2 : (⟨i, z⟩ : Σ i, p.Th i × S.B.P) = ⟨j, z'⟩ := Option.some.inj h
    cases h2
    exact ⟨rfl, rfl⟩

end Frame

end Paper11
