import Paper5.ExteriorLocal

/-!
# One repaired insertion (§14.3)

Before the repair, every star in the new region is copied from a
constant-divergence witness. The change is uniformly finite and the
old short paths supply the crossing condition. After the repair the
same copied stars remain fixed, and paths between any given finite
set of eligible endpoints have uniformly bounded lengths.
-/

noncomputable section
namespace Paper5.Reduction.Shapes
open Classical Cayley Finset

variable {G Z : Type} [Group G] [TopologicalSpace Z] [MulAction G Z]
  {S : Finset G} {k : ℕ} {H : ℤ} {D : Proper S} {J : ℕ → Shape G}
  {F : ℕ → Space S k H} {n : ℕ} {A : Z → Set (Mark G)} {a : Z → G → SiteData G} {l : ℝ}

theorem repair_one [Countable G] [CompactSpace Z]
    (amb : Ambient S) (hr : Ready D J (H : ℝ) l (n+1))
    (hh : History D J F (n+1)) (ha : Family D J F n A a)
    (hl : (k : ℝ) < l - loss J (n+1)) (hlp : 0 < l) (hH : l < H) :
    ∃ (B : Z → Set (Mark G)) (b : Z → G → SiteData G) (ρ : ℕ),
      (∀ z, Seeded D J (B z) n) ∧ (∀ p, IsClopen {z | p ∈ B z}) ∧
      Changed D A B ρ ∧ Continuous b ∧ (∀ z, Draws J F (B z) (b z)) ∧
      (∀ z x, ρ < D.d 1 x → b z x = a z x) ∧
      ∀ L : Set G, L.Finite → ∃ q, ∀ z, ∀ v ∈ L, v ∉ reserved (b z) →
        ∀ w ∈ L, w ∉ reserved (b z) → Connected S v w →
        Reach (FreeStep S H (reserved (b z)) (flow (b z))) q v w := by
  obtain ⟨B,hb,cb,r,cr⟩ := replant hr hh ha.placed ha.cl
  have sb := fun z => (hb z).toScattered
  obtain ⟨g,T,cg,vg,copy,fixed,holes,same⟩ := prescribe_local amb.symm hr ha sb cb cr
  have good (z) : Good S (H : ℝ) (l - loss J (n+1)) (region J (B z)) :=
    scattered_good (η := 1) hr (sb z) (le_of_lt (hlp.trans hH)) hlp
      (by simpa using hH) (fun U => by simpa using amb.boundary_ge U)
  have route (z) : Holes S (reserved (a z)) (largest J n) := by
    rw [(ha.draws z).region_eq]
    exact routingHoles (hr.prefix (Nat.le_succ _)) (ha.placed z).scattered
  obtain ⟨_,short⟩ := ha.short
  obtain ⟨h,ch,⟨U,fu,hu⟩,ok,paths⟩ := repair_after_insert amb route short
    (fun z => (ha.draws z).solves.valid) (fun z => (ha.draws z).solves.div)
    cg (clopen_region sb cb) vg fixed holes same good (by exact_mod_cast hl) (by simp)
  obtain ⟨R,bound⟩ := ((fu.union T.finite_toSet).image (D.d 1)).bddAbove
  let b : Z → G → SiteData G := fun z x =>
    (decide (x ∈ region J (B z)),fun s => if s ∈ S then h z x s else flow (a z) x s)
  have rb (z) : reserved (b z) = region J (B z) := by
    ext x
    simp [reserved,b]
  have fb (z x s) (hs : s ∈ S) : flow (b z) x s = h z x s := ite_eq_left hs
  refine ⟨B,b,max r R,hb,cb,fun z p d => cr z p ((le_max_left _ _).trans_lt d),?_,?_,?_,?_⟩
  · refine continuous_pi fun x => Continuous.prodMk ?_ (continuous_pi fun s => ?_)
    · exact ((spots_lc sb cb x).comp fun t => decide t.Nonempty).continuous
    · by_cases hs : s ∈ S
      · simp only [ite_eq_left hs]
        exact (continuous_apply s).comp ((continuous_apply x).comp ch)
      · simp only [ite_eq_right hs]
        exact (continuous_apply s).comp (continuous_snd.comp ((continuous_apply x).comp ha.cont))
  · intro z
    refine ⟨rb z,⟨?_,?_⟩,?_⟩
    · intro x s hs
      rw [fb z x s hs,fb z _ _ (amb.symm s hs)]
      exact (ok z).1 x s hs
    · intro x
      exact (sum_congr rfl (fb z x)).trans ((ok z).2.2 x)
    · intro p hp v hv s hs
      rw [fb z _ _ hs,← copy z p hp v hv s hs]
      by_contra ne
      exact ((ok z).2.1.2 _ _ ne).2.1 ⟨p,hp,(mem_hole J _ _ _).mpr ⟨v,hv,rfl⟩⟩
  · intro z x d
    have out : x ∉ U ∪ (T : Set G) :=
      fun e => not_lt_of_ge (bound (Set.mem_image_of_mem _ e)) ((le_max_right _ _).trans_lt d)
    refine Prod.ext (Bool.eq_iff_iff.mpr ?_) ?_
    · change x ∈ reserved (b z) ↔ x ∈ reserved (a z)
      rw [rb]
      exact (holes z x (fun e => out (.inr e))).symm
    · funext s
      by_cases hs : s ∈ S
      · exact (fb z x s hs).trans (hu z x (fun e => out (.inl e)) s hs)
      · exact ite_eq_right hs
  · intro L hL
    obtain ⟨q,hq⟩ := paths L hL
    refine ⟨q,fun z v hv a w hw u c => ?_⟩
    rw [rb z] at a u ⊢
    refine (hq z v hv a w hw u c).map ?_
    rintro x y ⟨left,right,s,hs,e,lt⟩
    exact ⟨left,right,s,hs,e,(fb z x s hs).trans_lt lt⟩

end Paper5.Reduction.Shapes
