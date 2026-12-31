import Paper8.RankExampleGrid
import Paper8.RankExampleSum

/-! §7.4. The particular countable hypercentral kernel in the paper
has no common polynomial exponent for two generators. -/

open Finset
open scoped Classical commutatorElement
noncomputable section
namespace Paper8.Jordan

theorem countable : Countable Kernel := by
  let : Countable F := by unfold F FreeGroup; infer_instance
  let : ∀ c, Countable (Factor c) := fun c => (QuotientGroup.mk'_surjective (relations c)).countable
  let Code := Σ t : Finset ℕ, ∀ c : t, Factor c.val
  let read (s : Code) (i : ℕ) : Factor i := if h : i ∈ s.1 then s.2 ⟨i,h⟩ else 1
  have finite (s : Code) : read s ∈ directSum := by
    apply s.1.finite_toSet.subset
    intro i hi
    by_contra hn
    exact hi (dite_eq_right hn)
  let decode (s : Code) : Kernel := ⟨read s,finite s⟩
  have sur : Function.Surjective decode := by
    intro x
    have h : {i | x.val i ≠ 1}.Finite := x.property
    let s : Code := ⟨h.toFinset,fun c => x.val c.val⟩
    refine ⟨s,Subtype.ext (funext fun i => ?_)⟩
    change read s i = x.val i
    unfold read
    split
    · rfl
    · rename_i hi
      exact (not_ne_iff.mp (fun e => hi (h.mem_toFinset.mpr e))).symm
  exact sur.countable

theorem exact_class (c n : ℕ) :
    (⊤ : Subgroup (Factor c)).lowerCentralSeries n = ⊥ ↔ c ≤ n := by
  constructor
  · intro h
    by_contra! small
    have mem (m : ℕ) : basis c m ∈ (⊤ : Subgroup (Factor c)).lowerCentralSeries m := by
      induction m with
      | zero => exact Subgroup.mem_top _
      | succ m ih =>
        rw [Subgroup.lowerCentralSeries_succ,Subgroup.commutator_comm]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) ih
    have eq : basis c n = 1 := Subgroup.mem_bot.mp (h ▸ mem n)
    have hi := basis_image (show 0 < c by omega) n
    rw [eq,map_one] at hi
    have e : (0:ℤ) = 1 :=
      (congrArg (fun x : Target c => x.left.toAdd ⟨n,small⟩) hi).trans (ite_eq_left rfl)
    omega
  · intro le
    exact eq_bot_iff.mpr ((Subgroup.lowerCentralSeries_antitone _ le).trans
      (Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mpr (central_factor c)).le)

variable {G R : Type} [Group G] [Group R]

theorem no_common_degree (ι : Kernel →* G) (hinj : Function.Injective ι)
    (d : ℕ) :
    ∃ S : Finset G, S.card ≤ 2 ∧ (∀ s ∈ S, s ∈ ι.range) ∧
      ∀ C : ℕ, ∃ m : ℕ, 0 < m ∧ C * m^d < (wordBall S m).card := by
  let c := d+1
  let j := ι.comp (includeFactor c)
  have inj : Function.Injective j := hinj.comp (include_inj c)
  refine ⟨pair j,(card_insert_le _ _).trans (by simp),?_,fun C => ?_⟩
  · intro s hs
    rcases mem_insert.mp hs with rfl|h
    · exact ⟨_,rfl⟩
    rw [mem_singleton.mp h]
    exact ⟨_,rfl⟩
  let L := lengthBound c
  let n := C*(c*L)^d + 1
  have hn : 0 < n := Nat.succ_pos _
  have hl : 0 < L := Nat.succ_pos _
  have hc : 0 < c := Nat.succ_pos _
  refine ⟨c*(n*L),by positivity,lt_of_lt_of_le ?_ (grid hc j inj n)⟩
  calc
    C * (c*(n*L))^d = C * (c*L)^d * n^d := by
      rw [mul_comm n L,← mul_assoc,mul_pow,mul_assoc]
    _ < n * n^d := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hn _)
    _ = n^c := (pow_succ' n d).symm

theorem not_polykernel (ι : Kernel →* G) (hinj : Function.Injective ι)
    (π : G →* R) (sub : ι.range ≤ π.ker) (b : ℕ → ℕ) : ¬ PolyKernel π b := by
  intro p
  obtain ⟨S,hs,hmem,bad⟩ := no_common_degree ι hinj (b 2)
  obtain ⟨C,hC⟩ := p 2 S hs (fun s h => sub (hmem s h))
  obtain ⟨m,hm,hlt⟩ := bad C
  exact hlt.not_ge (hC m hm)

theorem kernel_example : Countable Kernel ∧ Hypercentral Kernel ∧
    ∀ d : ℕ, ∃ S : Finset Kernel, S.card ≤ 2 ∧
      ∀ C : ℕ, ∃ m : ℕ, 0 < m ∧ C * m^d < (wordBall S m).card := by
  refine ⟨countable,hypercentral,fun d => ?_⟩
  obtain ⟨S,hs,_,hb⟩ := no_common_degree (MonoidHom.id Kernel) Function.injective_id d
  exact ⟨S,hs,hb⟩

end Paper8.Jordan
