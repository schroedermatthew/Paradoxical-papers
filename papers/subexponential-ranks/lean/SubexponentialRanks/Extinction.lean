import SubexponentialRanks.Obligations

/-! # §5.2. Countable exhaustion by direct removal of successful tests

Every atom is monotone under enlargement. Thus survival to every countable
stage enables the simultaneous finite extensions in Removal.bounded.
In the resulting model each listed prefix really has an infinite extension. -/

open Set Filter Ordinal
open scoped Classical Topology
noncomputable section
namespace SubexponentialRanks
namespace Removal

variable {X : Type} [MeasurableSpace X] {R : X → X → Prop}
    (p : Names R) (w : ℕ → X → ℕ)
    (G : LocallyFinite R) (F : LocallyFinite (flip R))

theorem survives {A D : Set X} (s : A ⊆ D) (x : X) (b : Atom)
    (h : holds p w A x b) (G : LocallyFinite R) (F : LocallyFinite (flip R)) :
    holds p w D x b := by
  rcases b with u | ⟨u,q,i,_|k⟩
  · exact s h
  · obtain ⟨z,e,r,a⟩ := h
    exact ⟨z,e,r,fun j => ⟨s (a j).1,(a j).2⟩⟩
  exact bad_mono (finite G F q) s h

include G F in
theorem enough (K : O → Set X) (h : ∀ i, i < ω₁ → (K i).Nonempty) (d : Antitone K)
    (e : ∀ i, i < ω₁ → ∀ x ∈ K (i+1), ∀ q : Q, ¬ Pass (dir R q) (K i) (w q.2) x) :
    Progress (rule p w) (showPt []) (fun i => holds p w (K i)) := by
  refine ⟨?_,fun i k l x a t => survives p w (d l) x a t G F,?_⟩
  · intro i l
    obtain ⟨x,hx⟩ := h i l
    exact ⟨x,show p.pt [] x ∈ K i by rw [p.root]; exact hx⟩
  intro i l x b t n
  have r := survives p w (d (show i ≤ i+1 by simp)) x b t G F
  rcases b with u | ⟨u,q,j,_|k⟩
  · obtain ⟨j,k,z⟩ := not_not.mp (mt success.mpr (e i l _ t (task n)))
    exact ⟨{many u (task n) j k},⟨j,k,z.1,Finset.mem_singleton_self _⟩,
      fun y hy => by rw [Finset.mem_singleton.mp hy]; exact z⟩
  · obtain ⟨y,hz,hy⟩ := Branch.next r
    obtain ⟨v,rfl⟩ := p.hit u x y q hy
    obtain ⟨a,c⟩ := Branch.start r
    refine ⟨{showPt u,live v q j},⟨by simp,c,v,by simp,hy⟩,?_⟩
    intro z hz'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz'
    rcases hz' with rfl|rfl
    · exact a
    exact hz
  exact list_answers p w G F r n

def displayed (S : Set Atom) (x : X) : Set X := {y | ∃ u, showPt u ∈ S ∧ p.pt u x = y}

variable {S : Set Atom} {x : X}
    (h : ∀ a ∈ S, ∀ n, ∃ U, rule p w a n U x ∧ ∀ y ∈ U, y ∈ S)

include h in
theorem actual {q : Q} {u : Code} {i} (t : live u q i ∈ S) :
    p.pt u x ∈ Branch.Live (dir R q) (displayed p S x) (w q.2) i := by
  let V := {j // live j q i ∈ S}
  have k (a : V) : showPt a.val ∈ S ∧ w q.2 (p.pt a.val x) ≤ i ∧
      ∃ b : V, dir R q (p.pt a.val x) (p.pt b.val x) := by
    obtain ⟨U,⟨v,c,y,r,z⟩,g⟩ := h _ a.prop 0
    exact ⟨g _ v,c,⟨y,g _ r⟩,z⟩
  choose f e using fun a => (k a).2.2
  let z (n : ℕ) := f^[n] (⟨u,t⟩ : V)
  refine ⟨fun n => p.pt (z n).val x,rfl,?_,fun j =>
    ⟨⟨_,(k (z j)).1,rfl⟩,(k (z j)).2.1⟩⟩
  intro j
  change dir R q (p.pt (z j).val x) (p.pt (z (j+1)).val x)
  rw [show z (j+1) = f (z j) from Function.iterate_succ_apply' ..]
  exact e (z j)

include h G F in
theorem fails {u : Code} (t : showPt u ∈ S) (q : Q) :
    ¬ Pass (dir R q) (displayed p S x) (w q.2) (p.pt u x) := by
  obtain ⟨m,rfl⟩ := onto q
  obtain ⟨U,⟨i,k,c,b⟩,g⟩ := h _ t m
  rw [success,not_not]
  refine ⟨i,k,c,fun l => ?_⟩
  obtain ⟨V,⟨n,a,s,r,f,inj,pos⟩,v⟩ := h _ (g _ b) l
  let D (j : Fin s) (t : Fin (n+1)) := p.pt (f j t) x
  have d : Function.Injective D := fun j y e => inj j y (congrFun e)
  have sub : range D ⊆ prefixes (dir R (task m)) (displayed p S x) (w (task m).2) i n
      (p.pt u x) := by
    rintro _ ⟨j,rfl⟩
    exact realize (pos j).1 (pos j).2.1 (fun a => actual p w h (v _ ((pos j).2.2 a)))
  have bound := ncard_le_ncard sub (prefixes_finite (finite G F _) _ _ _ _ _)
  rw [ncard_range_of_injective d,Nat.card_fin] at bound
  exact ⟨n,a,r.trans (rate_mono n bound)⟩

def TestsFor (R : X → X → Prop) (w : ℕ → X → ℕ) :=
  ∀ A : Set X, A.Nonempty → InOneComponent R A → ∃ x ∈ A, ∃ j,
    Pass R A (w j) x ∨ Pass (flip R) A (w j) x

include G F in
theorem extinction [StandardBorelSpace X] (m : ∀ j, Measurable (w j))
    (tests : TestsFor R w) (K : O → Set X) (d : Antitone K)
    (e : ∀ i, i < ω₁ → ∀ x ∈ K (i+1), ∀ q : Q, ¬ Pass (dir R q) (K i) (w q.2) x) :
    ∃ i, i < ω₁ ∧ K i = ∅ := by
  by_contra! no
  obtain ⟨a⟩ := names G F
  obtain ⟨x,T,t,ht⟩ := bounded (measurable_rule a w G F m)
    (enough a w G F K no d e)
  have co : InOneComponent R (displayed a T x) := by
    rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩
    exact a.link i j x
  obtain ⟨_,⟨u,hu,rfl⟩,j,hj|hj⟩ := tests (displayed a T x) ⟨_,[],t,rfl⟩ co
  · exact fails a w G F ht hu (true,j) hj
  exact fails a w G F ht hu (false,j) hj

#print axioms extinction

end Removal
end SubexponentialRanks
