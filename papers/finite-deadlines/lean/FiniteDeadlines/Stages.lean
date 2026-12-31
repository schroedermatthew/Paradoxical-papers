import FiniteDeadlines.LastBad

/-! # §5. Admissible stages and their union with finite classes -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines.Clockwork
namespace Plan
variable {B : Plan}


theorem m_level (B : Plan) (k : ℕ) :
    Measurable (fun p : B.X × B.X => B.level k p.1 p.2) := by
  have w (m : ℕ) : Measurable (fun p : B.X × B.X => same m p.1 p.2) := by
    apply Measurable.forall
    intro i
    by_cases l : m ≤ i
    · simp only [l,true_implies]
      have a (l : ℕ) : Measurable fun p : B.X × B.X => p.2.val l - p.1.val l :=
        ((measurable_pi_apply l).comp (measurable_subtypeVal.comp measurable_snd)).sub
          ((measurable_pi_apply l).comp (measurable_subtypeVal.comp measurable_fst))
      exact (a i).eq (a m)
    simp [l]
  have e (x y : B.X) : B.level k x y ↔
      x = y ∨ ∃ l : ℕ, last x = l ∧ last y = l ∧ 1 ≤ l ∧ l ≤ k ∧ same (l+1) x y := by
    refine or_congr Iff.rfl ⟨fun a => ⟨_,rfl,a.1.symm,a.2⟩,?_⟩
    rintro ⟨_,rfl,a,b⟩
    exact ⟨a.symm,b⟩
  simp_rw [e]
  apply Measurable.or (measurable_fst.eq measurable_snd)
  apply Measurable.exists
  intro l
  exact ((B.m_last.comp measurable_fst).eq measurable_const).and
    (((B.m_last.comp measurable_snd).eq measurable_const).and
      (measurable_const.and (measurable_const.and (w (l+1)))))

theorem bounded (B : Plan) (k : ℕ) : Admissible Z (B.level k) := by
  let s := Icc (-(2*B.q (k+1))) (2*B.q (k+1))
  refine ⟨B.m_level k,fun _ _ => inside, s.card,fun x => ?_⟩
  let f := fun i : ℤ => z i • x
  have sub : cell (B.level k) x ⊆ f '' (s : Set ℤ) := by
    rintro y (rfl|⟨a,_,c,d⟩)
    · refine ⟨0,mem_Icc.mpr ?_,one_smul Z x⟩
      have := B.positive (k+1)
      omega
    refine ⟨_,mem_Icc.mpr ?_,same_move d⟩
    have q : B.q (last x+1) ≤ B.q (k+1) := B.inc.monotone (Nat.succ_le_succ c)
    have h := x.property.1 (last x+1)
    have t := y.property.1 (last x+1)
    omega
  exact (Set.encard_mono sub).trans ((Set.encard_image_le _ _).trans_eq
    (Set.encard_coe_eq_coe_finsetCard _))

theorem finite (B : Plan) (k : ℕ) (x : B.X) : (cell (B.level k) x).Finite := by
  obtain ⟨_,s⟩ := (B.bounded k).size
  exact (Set.encard_le_coe_iff.mp (s x)).1

theorem past (B : Plan) (n : ℕ) : ∃ i, n < B.t i := ⟨n+1,B.strict.id_le _⟩

def tick (B : Plan) (n : ℕ) := Nat.find (B.past n)
abbrev stage (B : Plan) (n : ℕ) := B.level (B.tick n+1)

theorem tick_gt {k n : ℕ} (a : B.t k ≤ n) : k < B.tick n :=
  B.strict.lt_iff_lt.mp (a.trans_lt (Nat.find_spec (B.past n)))

theorem tick_mono (B : Plan) : Monotone B.tick := by
  intro n m le
  exact Nat.find_min' (B.past n) (le.trans_lt (Nat.find_spec (B.past m)))

theorem stage_tower (B : Plan) : Tower Z B.stage :=
  ⟨fun _ => B.m_level _,fun _ => B.finite _,fun h => nested (Nat.succ_le_succ
    (B.tick_mono h)),inside⟩

def unionR (B : Plan) : Setoid B.X where
  r x y := ∃ n, B.stage n x y
  iseqv := {
    refl := fun x => ⟨0,(B.stage 0).refl x⟩
    symm := by rintro x y ⟨i,h⟩; exact ⟨i,(B.stage i).symm h⟩
    trans := by
      rintro x y w ⟨i,a⟩ ⟨j,b⟩
      exact ⟨i+j,(B.stage _).trans (B.stage_tower.inc (by omega) a)
        (B.stage_tower.inc (by omega) b)⟩ }

theorem finite_union (x : B.X) : (cell B.unionR x).Finite := by
  apply (B.finite (last x) x).subset
  rintro y ⟨_,rfl|⟨a,b,_,d⟩⟩
  · exact Or.inl rfl
  exact Or.inr ⟨a,b,le_rfl,d⟩

end Plan
end FiniteDeadlines.Clockwork
