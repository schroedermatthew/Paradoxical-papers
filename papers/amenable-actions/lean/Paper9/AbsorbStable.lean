import Paper9.AbsorbAssign

/-! §6.1. All finite incidence conditions persist locally along
a tower. A rule for one fiber therefore works on a whole saturated
neighborhood, allowing an open enlargement of the thin set. -/

open Set Filter Topology
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] {R : X → X → Prop}

lemma stable_eq (t : AFTower R) {f g : X → X} (cf : Continuous f) (cg : Continuous g)
    (m : ∀ z, R (f z) (g z)) {x} (e : f x = g x) :
    ∀ᶠ z in 𝓝 x, f z = g z := by
  obtain ⟨V,o,h,sep⟩ := t.separated (f x)
  have h' : g x ∈ V := e ▸ h
  filter_upwards [cf.continuousAt (o.mem_nhds h),cg.continuousAt (o.mem_nhds h')] with z a b
  exact sep _ a _ b (m z)

variable [CompactSpace X]

lemma all_charts (t : AFTower R) (x : X) (P : X → X → Prop)
    (h : ∀ g : X ≃ₜ X, (∀ z, R z (g z)) → ∀ᶠ z in 𝓝 x, P z (g z)) :
    ∀ᶠ z in 𝓝 x, ∀ w, R z w → P z w := by
  obtain ⟨F,fin,m,cov⟩ := charts t
  have a : ∀ᶠ z in 𝓝 x, ∀ g ∈ F, P z (g z) :=
    fin.eventually_all.mpr (fun g hg => h g (m g hg))
  filter_upwards [a] with z hz
  intro w r
  obtain ⟨g,hg,rfl⟩ := cov _ _ r
  exact hz g hg

variable {A : Exhaustion R} {C W : Set X} {n k : ℕ} {f : X → X} {x : X}

lemma stable_rule (le : n ≤ k) (hc : IsClosed C) (ow : IsOpen W) (cw : C ⊆ W)
    (cf : Continuous f) (m : ∀ z, A.T k z (f z))
    (r : Rule A C C n (fiber (A.T k) x) f) :
    ∀ᶠ z in 𝓝 x, Rule A C W n (fiber (A.T k) z) f := by
  have t := A.tower k
  let e := t.equiv
  have fixed : ∀ᶠ z in 𝓝 x, ∀ y, A.T k z y → y ∈ C → f y = y := by
    apply all_charts t
    intro g hg
    by_cases c : g x ∈ C
    · have a := stable_eq t (cf.comp g.continuous) g.continuous
        (fun z => e.symm (m (g z))) (r.fixed _ (hg x) c)
      exact a.mono fun _ h _ => h
    · exact (g.continuous.continuousAt.eventually (hc.isOpen_compl.mem_nhds c)).mono
        (fun _ h q => (h q).elim)
  have large : ∀ᶠ z in 𝓝 x, ∀ y, A.T k z y →
      ∃ b ∈ fiber (A.T k) z, ∀ w ∈ fiber (A.T k) z, A.T n b w → f w = f y := by
    apply all_charts t
    intro g hg
    obtain ⟨b,hb,req⟩ := r.large _ (hg x)
    obtain ⟨h,rfl,mh⟩ := t.moves _ _ hb
    obtain ⟨F,fin,mv,cov⟩ := charts (A.tower n)
    have ev : ∀ᶠ z in 𝓝 x, ∀ a ∈ F, f (a (h z)) = f (g z) := by
      apply fin.eventually_all.mpr
      intro a ha
      have q (z) := e.trans (mh z) (A.mono le (mv _ ha (h z)))
      exact stable_eq t (cf.comp (a.continuous.comp h.continuous)) (cf.comp g.continuous)
        (fun z => e.trans (e.symm (e.trans (q z) (m _))) (e.trans (hg z) (m _)))
        (req _ (q x) (mv _ ha _))
    filter_upwards [ev] with z hz
    refine ⟨_,mh z,?_⟩
    intro w _ r'
    obtain ⟨a,ha,rfl⟩ := cov _ _ r'
    exact hz a ha
  have track : ∀ᶠ z in 𝓝 x, ∀ i ∈ Set.Iic n, ∀ y, A.T k z y →
      ∀ b, A.T i y b → f y ≠ f b → f y ∈ W ∧ A.T i y (f y) := by
    apply (Set.finite_Iic n).eventually_all.mpr
    intro i hi
    apply all_charts t
    intro g hg
    have ik := le_trans (show i ≤ n from hi) le
    have loc : ∀ᶠ y in 𝓝 (g x), ∀ b, A.T i y b → f y ≠ f b → f y ∈ W ∧ A.T i y (f y) := by
      apply all_charts (A.tower i)
      intro h mh
      by_cases a : f (g x) = f (h (g x))
      · have eq := stable_eq t cf (cf.comp h.continuous)
          (fun z => e.trans (e.symm (m z)) (e.trans (A.mono ik (mh z)) (m _))) a
        exact eq.mono fun _ eq ne => (ne eq).elim
      obtain ⟨c,b⟩ := r.track i hi _ (hg x) _ (e.trans (hg x) (A.mono ik (mh _))) (mh _) a
      obtain ⟨p,hp,mp⟩ := (A.tower i).moves _ _ b
      have eq := stable_eq t p.continuous cf
        (fun z => e.trans (e.symm (A.mono ik (mp z))) (m z)) hp
      filter_upwards [eq,cf.continuousAt (ow.mem_nhds (cw c))] with z eq w
      exact fun _ => ⟨w,eq ▸ mp z⟩
    exact g.continuous.continuousAt.eventually loc
  filter_upwards [fixed,large,track] with z a b c
  exact ⟨fun _ h => e.trans h (m _),a,b,fun i hi y hy w _ => c i hi y hy w⟩

end Paper9.Absorb
