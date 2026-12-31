import Paper9.PrimaryCore

/-! The cyclic levels in one Prüfer factor. A first missing generator
meets every strict overgroup. Every prime power map onto the group is
surjective, either by moving one level up or by coprimality. -/

open Set
namespace Paper9

variable {A : Type} [CommGroup A] {p : ℕ} {u : ℕ → A}

namespace Tower

lemma cyclic_mono (root : ∀ n, (u (n+1))^p = u n) :
    Monotone fun n => Subgroup.zpowers (u n) := by
  apply monotone_nat_of_le_succ
  intro n
  apply Subgroup.zpowers_le.mpr
  exact (root n) ▸ (Subgroup.zpowers (u (n+1))).pow_mem (Subgroup.mem_zpowers _) p

lemma finite_level (hp : p.Prime) (ord : ∀ n, orderOf (u n) = p^(n+1)) (n : ℕ) :
    IsOfFinOrder (u n) :=
  orderOf_pos_iff.mp ((ord n).symm ▸ pow_pos hp.pos _)

lemma recover (hp : p.Prime) (ord : ∀ n, orderOf (u n) = p^(n+1))
    (root : ∀ n, (u (n+1))^p = u n) {H L : Subgroup A}
    {k : ℕ} (earlier : ∀ i < k, u i ∈ H) {x : A} (hx : x ∉ H) (hl : x ∈ L)
    {n : ℕ} (hn : x ∈ Subgroup.zpowers (u n)) : u k ∈ L := by
  induction n with
  | _ =>
    obtain ⟨m,he⟩ := (Submonoid.mem_powers_iff _ _).mp
      ((finite_level hp ord _).mem_powers_iff_mem_zpowers.mpr hn)
    by_cases hd : p ∣ m
    · obtain ⟨r,rfl⟩ := hd
      rw [pow_mul] at he
      first
      | rw [show (u 0)^p = 1 by simpa [ord] using pow_orderOf_eq_one (u 0),one_pow] at he
        exact False.elim (hx (he ▸ H.one_mem))
      | rename_i n ih
        rw [root n] at he
        exact ih (he ▸ (Subgroup.zpowers (u n)).pow_mem (Subgroup.mem_zpowers _) r)
    · have gen : ∀ j, (u j)^m = x → u k ∈ L := by
        intro j hj
        have hc : m.Coprime (orderOf (u j)) := by
          rw [ord]
          exact (hp.coprime_iff_not_dvd.mpr hd).symm.pow_right _
        obtain ⟨r,hr⟩ := exists_pow_eq_self_of_coprime hc
        have mem : u j ∈ L := hr ▸ L.pow_mem (hj.symm ▸ hl) r
        have le : k ≤ j := le_of_not_gt fun e => hx (hj ▸ H.pow_mem (earlier j e) m)
        exact Subgroup.zpowers_le.mpr mem (cyclic_mono root le (Subgroup.mem_zpowers _))
      exact gen _ he

end Tower

lemma IsPruefer.torsion (h : IsPruefer A) (x : A) : IsOfFinOrder x := by
  obtain ⟨p,hp,u,ord,_,all⟩ := h
  obtain ⟨n,hn⟩ := all x
  exact (Tower.finite_level hp ord n).of_mem_zpowers hn

lemma IsPruefer.prime_root (h : IsPruefer A) {q : ℕ} (hq : q.Prime) (x : A) :
    ∃ y : A, y^q = x := by
  obtain ⟨p,hp,u,ord,root,all⟩ := h
  obtain ⟨n,hn⟩ := all x
  obtain ⟨m,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
    ((Tower.finite_level hp ord _).mem_powers_iff_mem_zpowers.mpr hn)
  by_cases e : q = p
  · exact ⟨(u (n+1))^m,by rw [e,pow_right_comm,root]⟩
  · have hc : q.Coprime (orderOf (u n)) := by
      rw [ord]
      exact ((Nat.coprime_primes hq hp).mpr e).pow_right _
    obtain ⟨r,hr⟩ := exists_pow_eq_self_of_coprime hc
    exact ⟨((u n)^r)^m,by rw [pow_right_comm _ m q,pow_right_comm _ r q,hr]⟩

theorem IsPruefer.condition (h : IsPruefer A) : ConditionI A := by
  classical
  obtain ⟨p,hp,u,ord,root,all⟩ := h
  intro H
  by_cases hu : ∃ n, u n ∉ H
  · let k := Nat.find hu
    refine ⟨{u k},fun d hd => (Finset.mem_singleton.mp hd).symm ▸ Nat.find_spec hu,
      fun L e => ⟨u k,Finset.mem_singleton_self _,?_⟩⟩
    have early (i) (hi : i < k) : u i ∈ H := by_contra fun hn => Nat.find_min hu hi hn
    obtain ⟨x,hx⟩ : ∃ x, x ∈ L ∧ x ∉ H := by
      by_contra! he
      exact e.not_ge (fun x h => he x h)
    obtain ⟨n,hn⟩ := all x
    exact Tower.recover hp ord root early hx.2 hx.1 hn
  · refine ⟨∅,by simp,fun L e => False.elim (e.not_ge ?_)⟩
    intro x _
    obtain ⟨n,hn⟩ := all x
    exact Subgroup.zpowers_le.mpr (by_contra fun he => hu ⟨n,he⟩) hn

end Paper9
