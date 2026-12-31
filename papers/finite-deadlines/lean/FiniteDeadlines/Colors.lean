import FiniteDeadlines.Region

/-! §3.2. Alternating the enlarged regions. For each color, an enlargement
of the other color traps every short step from a protected old cell. -/
open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace FiniteDeadlines
variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [MeasurableSpace X]
  {B : Balls G} {r : ℕ}

namespace Region

structure Sequence (B : Balls G) (r : ℕ) (X : Type*) [MulAction G X] [TopologicalSpace X]
    [MeasurableSpace X] where
  D : ℕ → Region B r X
  init : (D 0).U = ∅
  inc : ∀ n, (D n).U ⊆ (D (n+1)).U
  often : ∀ i : ℕ, i < 2 → ∀ᶠ x in residual X,
    ∃ n, n%2 = i ∧ x ∈ (D (n+1)).U ∧ (D n).buffered (D (n+1)) x

theorem sequence [Countable G] [SecondCountableTopology X] [T2Space X]
    [BorelSpace X] [Nonempty X] [ContinuousConstSMul G X]
    (B : Balls G) (r : ℕ) (free : Free G X) : Nonempty (Sequence B r X) := by
  obtain ⟨b,c,ne,basis⟩ := exists_countable_basis X
  have : Countable b := c.to_subtype
  have : Nonempty b := by
    obtain ⟨s,hs,_⟩ := basis.mem_nhds_iff.mp (univ_mem (f := 𝓝 (Classical.arbitrary X)))
    exact ⟨⟨s,hs⟩⟩
  obtain ⟨u,onto⟩ := exists_surjective_nat b
  have live (i) : (u i).val.Nonempty := ne_empty_iff_nonempty.mp fun h =>
    ne (h ▸ (u i).prop)
  choose step a sub op inhabited ext using fun (n : ℕ) (D : Region B r X) =>
    enlarge free D (basis.isOpen (u (n/2)).prop) (live (n/2))
  let D := Nat.rec (motive := fun _ => Region B r X) (empty B r X) step
  let A (n) := a n (D n)
  have he (n) : (D n).Enlarges (D (n+1)) (A n) := ext n _
  refine ⟨⟨D,rfl,fun n => (he n).1,fun i hi => ?_⟩⟩
  let U := ⋃ k : ℕ, A (2*k+i)
  have o : IsOpen U := isOpen_iUnion fun _ => op _ _
  have d : Dense U := by
    rw [dense_iff_inter_open]
    rintro V ov ⟨x,hx⟩
    obtain ⟨W,hw,_,into⟩ := basis.exists_subset_of_mem_open hx ov
    obtain ⟨k,hk⟩ := onto ⟨W,hw⟩
    obtain ⟨y,hy⟩ := inhabited (2*k+i) (D _)
    have m := sub _ _ hy
    rw [show (2*k+i)/2 = k by omega,hk] at m
    exact ⟨y,into m,mem_iUnion.mpr ⟨k,hy⟩⟩
  have h : U ∈ residual X := mem_residual_iff.mpr
    ⟨{U},by simpa using o,by simpa using d,countable_singleton _,by simp⟩
  filter_upwards [h] with x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  exact ⟨2*k+i,by omega,(he _).2.1 hk,(he _).2.2 _ hk⟩

namespace Sequence
variable (s : Sequence B r X)

def color (i : ℕ) := {x | ∃ n : ℕ, n%2 = i ∧ x ∈ (s.D (n+1)).U ∧ x ∉ (s.D n).U}

theorem bColor (i) : MeasurableSet (s.color i) :=
  (Measurable.exists fun n => measurable_const.and
    ((s.D (n+1)).borel.mem.and (s.D n).borel.mem.not)).setOf

theorem old {x : X} {i n : ℕ} (hx : x ∈ s.color i) (other : n%2 ≠ i)
    (mem : x ∈ (s.D (n+1)).U) : x ∈ (s.D n).U := by
  obtain ⟨j,hj,e,h⟩ := hx
  have mono : Monotone (fun m => (s.D m).U) := monotone_nat_of_le_succ s.inc
  rcases lt_trichotomy j n with a|a|a
  · exact mono a e
  · exact (other (a ▸ hj)).elim
  exact (h (mono a mem)).elim

def guard (i n : ℕ) (x : X) := n%2 ≠ i ∧ x ∈ (s.D n).U ∧ (s.D n).buffered (s.D (n+1)) x
def piece (i : ℕ) := {x | x ∈ s.color i ∧ ∃ n, s.guard i n x}

theorem adjacent {i n : ℕ} {x y : X} (hx : s.guard i n x)
    (hy : y ∈ s.color i) (close : B.close r x y) :
    s.guard i n y ∧ (s.D n).f x = (s.D n).f y := by
  obtain ⟨g,hg,eq⟩ := Balls.tri (Balls.rev ((s.D n).near x)) close
  have mem := s.old hy hx.1 (eq ▸ hx.2.2 g hg)
  have same := (s.D n).same hx.2.1 mem close
  exact ⟨⟨hx.1,mem,fun h hh => by rw [← same]; exact hx.2.2 _ hh⟩,same⟩

theorem cover : ∀ᶠ x in residual X, x ∈ s.piece 0 ∨ x ∈ s.piece 1 := by
  filter_upwards [s.often 0 (by decide),s.often 1 (by decide)] with x h0 h1
  obtain ⟨j,hj,a,b⟩ := h0
  obtain ⟨k,hk,c,d⟩ := h1
  have hit : ∃ n, x ∈ (s.D (n+1)).U := ⟨j,a⟩
  let n := Nat.find hit
  have color : x ∈ s.color (n%2) := by
    refine ⟨n,rfl,Nat.find_spec hit,?_⟩
    cases e : n with
    | zero => simp [s.init]
    | succ l => exact Nat.find_min hit (show l < Nat.find hit by change l < n; omega)
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with e|e
  · rw [e] at color
    exact .inl ⟨color,k,by omega,s.old color (by omega : k%2 ≠ 0) c,d⟩
  rw [e] at color
  exact .inr ⟨color,j,by omega,s.old color (by omega : j%2 ≠ 1) a,b⟩

end Sequence
end Region
end FiniteDeadlines
