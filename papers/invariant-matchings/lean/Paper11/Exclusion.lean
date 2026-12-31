import Paper11.Degrees
import Paper11.NameLoads
import Paper11.TableTest

/-!
# Paper 11: the finite Borel exclusions (Section 8.4)

The trees with infinite marks over the point `p_*` form a closed set that the old edges leave invariant. It is a copy of the space of unmarked trees. The `A`-levels of the
tree space `1 - s` are on side `s`, and only old edges meet them. So a Borel matching that covers side `s` gives a load for the test of Section 3.2.
-/

namespace Paper11

open Set Paper3 PartialForests BlockTreeSpec

namespace Frame

variable {p : Par} {S : Frame p}

/-- The copy of an unmarked tree with infinite marks over the point `p_*`. -/
def slicePt (S : Frame p) (i : Bool) (x : (p.kind i).T) : S.Y := S.old i (Kind.inf x, S.p₀)

theorem continuous_slicePt (S : Frame p) (i : Bool) : Continuous (S.slicePt i) :=
  (S.emb_old i).cont.comp (Kind.continuous_inf.prodMk continuous_const)

theorem slicePt_turn (S : Frame p) (i : Bool) (c : (p.kind i).Col) (x : (p.kind i).T) :
    S.one.t (.old i c) (S.slicePt i x) = S.slicePt i ((p.spec i).fullTurn c x) := by
  rw [slicePt, one_old, Kind.turnFun_inf]; rfl

/-- The levels on the other side than the terminals are nonterminal. -/
theorem notMem_terminals {i : Bool} {x : (p.kind i).T} (hx : Par.treeSide x = !i) : x ∉ (p.kind i).terminals := fun h => by
  rw [treeSide_terminal h] at hx; cases i <;> cases hx

/-- **Section 8.4.** Below `h ^ (2 m)` the counts of the Borel matchings that cover side `s` belong to `T_s`. We state the result for any graph that contains the old edges
of a slice, such that no other edge meets the `A`-levels. -/
theorem mem_of_borel_slice {T : Bool → AddSubmonoid ℕ} (hT : p.Fits T) (s : Bool) {k : ℕ} (hk : k < p.h ^ (2 * p.m))
    (g : (p.kind (!s)).Col → (p.kind (!s)).T → ℕ) (hoff : ∀ c x, x ∉ Kind.act c → g c x = 0) (hinv : ∀ c x, x ∈ Kind.act c → g c ((p.spec (!s)).fullTurn c x) = g c x)
    (hb : ∀ c v, @MeasurableSet _ (borel (p.kind (!s)).T) (g c ⁻¹' {v})) (hlo : ∀ x, Par.treeSide x = s → k ≤ ∑ c, g c x)
    (hhi : ∀ x, Par.treeSide x = !s → ∑ c, g c x ≤ k) : k ∈ T s := by
  refine source_test hT s hk (fun x c => g c x) ⟨fun x c h => hoff c x h, fun x c h => hinv c x h⟩ ?_ hlo hhi
  let : MeasurableSpace (p.kind (!s)).T := borel _
  have : BorelSpace (p.kind (!s)).T := ⟨rfl⟩
  exact isBorelMap_pi (f := fun x c => g c x) fun c v => hb c v

variable (J : S.Join)

theorem Join.mem_of_borel [MeasurableSpace S.Y] [BorelSpace S.Y] {T : Bool → AddSubmonoid ℕ} (hT : p.Fits T) {s : Bool} {k : ℕ} (hk : k < p.h ^ (2 * p.m))
    {f : NN p → S.Y → ℕ} (hf : Covers J.sys S.side s k f) (hb : ∀ n, IsBorelMap (f n)) : k ∈ T s := by
  have hsum : ∀ x : (p.kind (!s)).T, ∑ n, f n (S.slicePt (!s) x) = ∑ c, f (.inl (.inl (.old (!s) c))) (S.slicePt (!s) x) + f (.inl (.inl (.term (!s)))) (S.slicePt (!s) x) :=
    fun x => J.sum_at_old fun n hn => hf.off n _ hn
  refine mem_of_borel_slice hT s hk (fun c x => f (.inl (.inl (.old (!s) c))) (S.slicePt (!s) x)) ?_ ?_ ?_ ?_ ?_
  · intro c x hx
    refine hf.off _ _ fun h => hx ?_
    obtain ⟨q, hq, hq'⟩ : S.slicePt (!s) x ∈ S.old (!s) '' {q : (p.kind (!s)).H × S.B.P | Kind.forget q.1 ∈ Kind.act c} := h
    have h1 := (S.emb_old (!s)).inj hq'
    rw [h1] at hq; exact hq
  · intro c x hx
    have h1 : S.slicePt (!s) x ∈ J.sys.act (.inl (.inl (.old (!s) c))) := (S.act_old (i := !s) (q := (Kind.inf x, S.p₀)) (n := .old (!s) c)).2 (Or.inl ⟨c, rfl, hx⟩)
    have h2 := hf.inv _ _ h1
    rw [show J.sys.t (.inl (.inl (.old (!s) c))) (S.slicePt (!s) x) = S.slicePt (!s) ((p.spec (!s)).fullTurn c x) from S.slicePt_turn (!s) c x] at h2
    exact h2
  · intro c v
    let : MeasurableSpace (p.kind (!s)).T := borel _
    have : BorelSpace (p.kind (!s)).T := ⟨rfl⟩
    exact (S.continuous_slicePt (!s)).measurable (hb _ v)
  · intro x hx
    have h1 := hf.source (S.slicePt (!s) x) hx
    rw [hsum] at h1
    have h2 : f (.inl (.inl (.term (!s)))) (S.slicePt (!s) x) = 0 := by
      refine hf.off _ _ fun h => ?_
      rcases (S.act_old (i := !s) (q := (Kind.inf x, S.p₀)) (n := .term (!s))).1 h with ⟨c, hc, -⟩ | ⟨-, h3⟩
      · cases hc
      · exact notMem_terminals (x := x) (by rw [hx, Bool.not_not]) h3
    rwa [h2, add_zero] at h1
  · intro x hx
    have h1 := hf.target (S.slicePt (!s) x) hx
    rw [hsum] at h1
    exact le_trans (Nat.le_add_right _ _) h1

end Frame

end Paper11
