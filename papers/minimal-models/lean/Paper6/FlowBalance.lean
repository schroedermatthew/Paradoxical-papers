import Paper6.FlowAugment

/-! # §9.2. Balancing all defects and recovering free connectivity -/

noncomputable section
namespace Paper6.Flow.Network
open Classical Finset Relation

variable {V E : Type} (G : Network V E) (C k : ℤ) (P : Set V) (f : E → ℤ)
  {T : Finset V} {g : E → ℤ} {v w : V}

theorem transfer_balanced (hb : G.balanced k P f T)
    (hv : 0 < G.defect k f v) (hw : G.defect k f w < 0)
    (same : G.component v = G.component w) (ht : G.transfer C k P f v w g) :
    G.balanced k P g T := by
  obtain ⟨h1,h2⟩ := hb.1 _ hv.ne'
  obtain ⟨h3,h4⟩ := hb.1 _ hw.ne
  constructor
  · intro x hx
    by_cases h : v = x
    · exact h ▸ ⟨h1,h2⟩
    by_cases h' : w = x
    · exact h' ▸ ⟨h3,h4⟩
    apply hb.1
    simpa [ht.2.2,h,h'] using hx
  intro x
  simp_rw [ht.2.2]
  rw [sum_add_distrib,sum_sub_distrib,hb.2]
  simp [h1,h3,same]

def mass (T : Finset V) := ∑ x ∈ T, (G.defect k f x).natAbs

/-- The sum of absolute defects falls by exactly two. -/
theorem mass_drop (hb : G.balanced k P f T)
    (hv : 0 < G.defect k f v) (hw : G.defect k f w < 0)
    (ht : G.transfer C k P f v w g) : G.mass k g T + 2 = G.mass k f T := by
  have hn : v ≠ w := by intro h; subst w; omega
  have step (x : V) : (G.defect k f x).natAbs =
      (G.defect k g x).natAbs + (if v = x then 1 else 0) + (if w = x then 1 else 0) := by
    rw [ht.2.2]
    by_cases h : v = x
    · subst x
      simp only [ite_eq_right hn.symm,↓reduceIte]
      omega
    simp only [ite_eq_right h]
    by_cases h' : w = x
    · subst x
      simp only [↓reduceIte]
      omega
    simp only [ite_eq_right h']
    omega
  unfold mass
  simp_rw [step]
  rw [sum_add_distrib,sum_add_distrib]
  simp [(hb.1 _ hv.ne').1,(hb.1 _ hw.ne).1,Nat.add_assoc]

theorem repair {f : E → ℤ} (hf : G.valid C f) (hex : G.expands C k P) (hc : G.crosses C P f)
    (hb : G.balanced k P f T) :
    ∃ g, G.valid C g ∧ G.changes P f g ∧ ∀ x, G.divergence g x = k := by
  by_cases hit : ∃ v, 0 < G.defect k f v
  · obtain ⟨v,hv⟩ := hit
    have out := (hb.1 _ hv.ne').2
    have neg : ∃ w, ReflTransGen (G.free C P f) v w ∧ G.defect k f w < 0 := by
      by_contra! h
      exact hv.ne' (G.reachable C k P f hf hex hc hb out h).1
    obtain ⟨w,path,hw⟩ := neg
    obtain ⟨g,ht⟩ := G.route C k P f hf path
    have hcg := G.crosses_change C P f hc ∅ (fun _ _ => Iff.rfl) ht.2.1.1
    have hbg := G.transfer_balanced C k P f hb hv hw (G.stays_path C P f out path).1.symm ht
    obtain ⟨a,ha,hch,he⟩ := repair ht.1 hex hcg hbg
    exact ⟨a,ha,G.changes_trans P f ht.2.1 hch,he⟩
  push Not at hit
  refine ⟨f,hf,G.changes_refl P f,fun x => ?_⟩
  by_contra hx
  have hn : G.defect k f x < 0 := (hit x).lt_of_ne (sub_ne_zero.mpr (Ne.symm hx))
  have hm := (hb.1 x hn.ne).1
  have hs := sum_lt_sum (s := T.filter fun y => G.component y = G.component x)
    (fun y _ => hit y) ⟨x,mem_filter.mpr ⟨hm,rfl⟩,hn⟩
  rw [hb.2,sum_const_zero] at hs
  exact (lt_irrefl _) hs
termination_by G.mass k f T
decreasing_by
  have := G.mass_drop C k P f hb hv hw ht
  omega

/-- (22). There is a finite repair away from the protected set, and
every such repair has free paths between exterior vertices in one coset. -/
theorem equation22 (hf : G.valid C f) (hex : G.expands C k P) (hc : G.crosses C P f)
    (hb : G.balanced k P f T) :
    (∃ g, G.valid C g ∧ G.changes P f g ∧ ∀ x, G.divergence g x = k) ∧
    ∀ g, G.valid C g → G.changes P f g → (∀ x, G.divergence g x = k) →
      ∀ v ∉ P, ∀ w ∈ G.exterior P v, ReflTransGen (G.free C P g) v w := by
  refine ⟨G.repair C k P hf hex hc hb,?_⟩
  intro g hg ch hd v hv
  have zero (x) : G.defect k g x = 0 := sub_eq_zero.mpr (hd x).symm
  have hbg : G.balanced k P g ∅ := ⟨fun x h => (h (zero x)).elim,by simp⟩
  have hcg := G.crosses_change C P f hc ∅ (fun _ _ => Iff.rfl) ch.1
  exact (G.reachable C k P g hg hex hcg hbg hv (fun w _ => (zero w).ge)).2

end Paper6.Flow.Network
