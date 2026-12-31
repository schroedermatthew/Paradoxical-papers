import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Paper2.Filling
import Paper2.RationalSupport

/-! §6.2. For the stabilization argument it suffices to put one free
binary stream on a whole component. Each fixed slice retains every old
edge. Slice charges first detect individual tests. Rational mixing gives
one invariant charge strictly positive on every nonempty clopen. -/

noncomputable section
open Classical TopologicalSpace
namespace Paper2.Graph
open Filling

variable {V I J : Type} [TopologicalSpace V] (G : Graph V I)

abbrev Stream := ℕ → Bool

def streams : Graph (V × Stream) I where
  left := Prod.fst ⁻¹' G.left
  left_clopen := G.left_clopen.preimage continuous_fst
  active i := Prod.fst ⁻¹' G.active i
  clopen i := (G.clopen i).preimage continuous_fst
  turn i := (G.turn i).prodCongr (Homeomorph.refl _)
  invol i x := Prod.ext (G.invol i x.1) rfl
  stays i x := G.stays i x.1
  changes i x := G.changes i x.1
  unique x i j h k e := G.unique x.1 i j h k (congrArg Prod.fst e)

theorem streams_acyclic (hG : G.graph.IsAcyclic) : G.streams.graph.IsAcyclic := by
  intro v p hp
  let S := {u : V × Stream | u.2 = v.2}
  have hs : ∀ u ∈ p.support, u ∈ S := by
    intro u hu
    have h := SimpleGraph.Walk.reachable_of_mem_support p.start_mem_support hu
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    clear hu
    induction h with
    | refl => exact rfl
    | tail _ he ih =>
      obtain ⟨_,_,rfl⟩ := he
      exact ih
  let f : G.streams.graph.induce S →g G.graph :=
    { toFun := fun x => x.val.1
      map_rel' := by
        intro x y e
        obtain ⟨i,ha,he⟩ := e
        exact ⟨i,ha,congrArg Prod.fst he⟩ }
  have hf : Function.Injective f := fun x y he =>
    Subtype.ext (Prod.ext he (x.property.trans y.property.symm))
  apply hG.comap f hf (p.induce S hs)
  apply SimpleGraph.Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
  simpa using hp

def forceBit (n : ℕ) (b : Bool) (x : V × Stream) : V × Stream :=
  (x.1,fun k => if k = n then b else x.2 k)

theorem continuous_force (n : ℕ) (b : Bool) : Continuous (forceBit (V := V) n b) := by
  apply continuous_fst.prodMk
  apply continuous_pi
  intro k
  by_cases e : k = n
  · simp [e]
    exact continuous_const
  · simp [e]
    exact (continuous_apply k).comp (continuous_snd (X := V) (Y := Stream))

theorem finite_bits [CompactSpace V] {U : Set (V × Stream)} (hU : IsClopen U) :
    ∃ l : ℕ, ∀ j ≥ l, ∀ b, forceBit j b ⁻¹' U = U := by
  let A (n : ℕ) : Set (V × Stream × Stream) :=
    {p | (p.1,p.2.1) ∈ U ∧ (p.1,p.2.2) ∉ U ∧ ∀ k < n, p.2.1 k = p.2.2 k}
  have closed (n : ℕ) : IsClosed (A n) := by
    have h : IsClosed {p : V × Stream × Stream | ∀ k < n, p.2.1 k = p.2.2 k} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply k).comp continuous_snd.fst)
          ((continuous_apply k).comp continuous_snd.snd)
    exact (hU.1.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      ((hU.compl.1.preimage (continuous_fst.prodMk continuous_snd.snd)).inter h)
  obtain ⟨n,hn⟩ : ∃ n, ¬(A n).Nonempty := by
    by_contra! h
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
      (fun _ _ he => ⟨he.1,he.2.1,fun k hk => he.2.2 k (by omega)⟩) h
      (closed 0).isCompact closed
    replace hp := Set.mem_iInter.mp hp
    have he : p.2.1 = p.2.2 := funext fun k => (hp (k+1)).2.2 k (by omega)
    apply (hp 0).2.1
    rw [← he]
    exact (hp 0).1
  refine ⟨n,fun j hj b => ?_⟩
  ext p
  have h (k : ℕ) (hk : k < n) : (forceBit j b p).2 k = p.2 k := ite_eq_right (by omega)
  exact ⟨fun h₁ => byContradiction fun h₂ => hn ⟨(p.1,(forceBit j b p).2,p.2),h₁,h₂,h⟩,
    fun h₁ => byContradiction fun h₂ => hn ⟨(p.1,p.2,(forceBit j b p).2),h₁,h₂,fun k hk => (h k hk).symm⟩⟩

def fresh [CompactSpace V] : Fresh (V × Stream) G.streams.pairs where
  bit n := {x | x.2 n = true}
  clopen n := (isClopen_discrete {true}).preimage ((continuous_apply n).comp continuous_snd)
  force := forceBit
  continuous := continuous_force
  one n x := by simp [forceBit]
  zero n x := by simp [forceBit]
  finite _ h := finite_bits h
  commutes n b r hr := by
    obtain ⟨i,hc,hs,he⟩ := hr
    refine ⟨i,hc.preimage (continuous_force n b),fun x hx => @hs (forceBit n b x) hx,?_⟩
    change forceBit n b ⁻¹' r.2 = G.streams.turn i '' (forceBit n b ⁻¹' r.1)
    rw [he]
    ext x
    constructor
    · rintro ⟨y,hy,hyx⟩
      refine ⟨_,?_,G.streams.invol i x⟩
      change G.streams.turn i (forceBit n b x) ∈ r.1
      rw [← hyx,G.streams.invol]
      exact hy
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,hy,rfl⟩

def Supported : Prop := ∀ U, IsClopen U → U.Nonempty →
  ∃ r : Set V → ℚ, ClopenCharge r ∧ (∀ i A, IsClopen A → r A = r (G.turn i '' A)) ∧
    (∀ A, IsClopen A → 0 ≤ r A) ∧ 0 < r U

theorem slice_charge (s : Stream) {r : Set V → ℚ} (hr : Invariant G.pairs r) :
    Invariant G.streams.pairs (fun U => r ((fun x => (x,s)) ⁻¹' U)) := by
  have hc : Continuous (fun x : V => (x,s)) := continuous_id.prodMk continuous_const
  constructor
  · intro U A hu ha
    exact hr.1 _ _ (hu.preimage hc) (ha.preimage hc)
  · intro t ht
    obtain ⟨i,hu,hs,he⟩ := ht
    refine hr.2 ((fun x => (x,s)) ⁻¹' t.1,(fun x => (x,s)) ⁻¹' t.2)
      ⟨i,hu.preimage hc,fun x hx => @hs (x,s) hx,?_⟩
    change (fun x => (x,s)) ⁻¹' t.2 = G.turn i '' ((fun x => (x,s)) ⁻¹' t.1)
    rw [he]
    ext x
    constructor
    · rintro ⟨⟨y,t⟩,hy,e⟩
      have h : t = s := congrArg Prod.snd e
      subst t
      exact ⟨y,hy,congrArg Prod.fst e⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,hy,rfl⟩

theorem streams_supported (H : G.Supported) : G.streams.Supported := by
  rintro U hU ⟨⟨x,s⟩,hx⟩
  obtain ⟨r,hr,hi,hp,he⟩ := H ((fun a => (a,s)) ⁻¹' U)
    (hU.preimage (continuous_id.prodMk continuous_const)) ⟨x,hx⟩
  let f := fun x : V => (x,s)
  have hc : Continuous f := continuous_id.prodMk continuous_const
  refine ⟨fun A => r (f ⁻¹' A),fun U A hu ha => hr _ _ (hu.preimage hc) (ha.preimage hc),
    ?_,fun A ha => hp _ (ha.preimage hc),he⟩
  intro i A hA
  have h : f ⁻¹' (G.streams.turn i '' A) = G.turn i '' (f ⁻¹' A) := by
    ext x
    constructor
    · rintro ⟨⟨y,t⟩,hy,e⟩
      have eq : t = s := congrArg Prod.snd e
      subst t
      exact ⟨y,hy,congrArg Prod.fst e⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,hy,rfl⟩
  exact (hi i _ (hA.preimage hc)).trans (congrArg r h.symm)

/-- One invariant reference charge for every test of the old space,
including the component-wide binary coordinates. -/
theorem reference [CompactSpace V] [SecondCountableTopology V] (H : G.Supported) :
    ∃ ρ, Invariant G.streams.pairs ρ ∧
      ∀ U, IsClopen U → U.Nonempty → 0 < ρ U := by
  obtain ⟨ρ,hρ,hi,_,hp⟩ := rational_full_support
    (fun i => ⇑(G.streams.turn i)) (G.streams_supported H)
  refine ⟨ρ,⟨hρ,?_⟩,hp⟩
  rintro t ⟨i,hu,_,e⟩
  rw [e]
  exact hi i _ hu

theorem streams_fill [Nonempty V] [CompactSpace V] [T2Space V] [SecondCountableTopology V]
    [TotallyDisconnectedSpace V] [Finite J] (H : G.Supported)
    {μ : J → Set V → ℚ} (hμ : ∀ i, Invariant G.pairs (μ i)) :
    ∃ ν : J → Set (V × Stream) → ℚ, (∀ i, Invariant G.streams.pairs (ν i)) ∧
      (∀ A, IsClopen A → ∀ i, ν i (Prod.fst ⁻¹' A) = μ i A) ∧ Fills ν := by
  obtain ⟨ρ,hρ,hpos⟩ := G.reference H
  obtain ⟨ν,hν,hfix,hf⟩ := G.fresh.fill hρ hpos
    (fun i => G.slice_charge (fun _ => false) (hμ i)) G.streams.pairs_clopen
  exact ⟨ν,hν,fun A hA => hfix _ (hA.preimage continuous_fst) (fun _ _ => rfl),hf⟩

end Paper2.Graph
