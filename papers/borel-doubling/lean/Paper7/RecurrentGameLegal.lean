import Paper7.RecurrentGameBase

/-! # Paper 7 §6.1. Closed tests and gluing at a signed edge -/

noncomputable section
open Set Function Classical
namespace Paper7.Recurrent.Game
variable {n : ℕ} {a : Slot} {p q : Prop} {z : Raw}

def across (a : Slot) (z : Raw) := translate z (edge a)

@[simp] theorem back (a : Slot) (z : Raw) : across (rev a) (across a z) = z := by
  funext u
  simp [across,translate,edge_rev]

theorem across_smul (a : Slot) (x : Z n) :
    across a x.val = (moveTo a x).val := by
  funext u
  obtain ⟨v,i⟩ := u
  simp [across,translate,moveTo]

theorem across_trans (a : Slot) (z : Raw) (v : Γ) :
    across a (translate z v) = translate z (v * edge a) := by
  funext u
  simp [across,translate,mul_assoc]

theorem across_cont (a : Slot) : Continuous (across a) :=
  continuous_pi fun u => continuous_apply (edge a * u.1,u.2)

theorem Good.earlier {s t : ℕ} (h : Good n a p q z t) (le : s ≤ t) :
    Good n a p q z s :=
  ⟨fun e => h.status (e.trans le),
    fun v hv i e => h.stars v hv i (e.trans le),
    fun v hv b hb e f => h.edges v hv b hb (e.trans le) (f.trans le)⟩

theorem good_closed (n : ℕ) (a : Slot) (p q : Prop) (t : ℕ) :
    IsClosed {z | Good n a p q z t} := by
  have one (x : Γ × ℕ) (R : Star → Prop) :
      IsClosed {z : Raw | R (z x)} :=
    (isClosed_discrete {s | R s}).preimage (continuous_apply x)
  have two (x y : Γ × ℕ) (R : Star × Star → Prop) :
      IsClosed {z : Raw | R (z x,z y)} :=
    (isClosed_discrete {s | R s}).preimage
      ((continuous_apply x).prodMk (continuous_apply y))
  have loc (v : Γ) (i : ℕ) : IsClosed {z | Local n z v i} := by
    have e : {z | Local n z v i} =
        {z : Raw | counts n i (z (v,i)) ∧ fits (plan n i) (z (v,i)) ∧
          ∀ b ∈ (z (v,i)).out, rev b ∉ (z (v,i)).inc} ∩
        {z : Raw | ∀ u ∈ (plan n i).patch, 0 < i → (z (v,i)).inc.Nonempty →
          z (v * FreeGroup.mk u.1,u.2) = (plan n i).witness (FreeGroup.mk u.1,u.2)} := by
      ext x
      constructor
      · rintro ⟨s,h,d,e⟩
        exact ⟨⟨s,h,d⟩,fun u hu pos inc => e pos inc u hu⟩
      · rintro ⟨⟨s,h,d⟩,e⟩
        exact ⟨s,h,d,fun pos inc u hu => e u hu pos inc⟩
    rw [e]
    refine IsClosed.inter (one (v,i) (fun s => counts n i s ∧ fits (plan n i) s ∧
      ∀ b ∈ s.out, rev b ∉ s.inc)) ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      two (v,i) (v * FreeGroup.mk u.1,u.2) (fun s =>
        s.1.inc.Nonempty → s.2 = (plan n i).witness (FreeGroup.mk u.1,u.2))
  have e : {z | Good n a p q z t} =
      {z | reveal n 1 (level n a) ≤ t → Status n a p q z} ∩
      {z | ∀ v, Away a v → ∀ i, reveal n v i ≤ t → Local n z v i} ∩
      {z | ∀ v, Away a v → ∀ b, Away a (v * edge b) →
        reveal n v (level n b) ≤ t → reveal n (v * edge b) (level n b) ≤ t → Link n z v b} := by
    ext x
    exact ⟨fun h => ⟨⟨h.status,h.stars⟩,h.edges⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [e]
  simp only [ofPred_forall]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun _ => one (1,level n a) (fun s =>
      (a ∈ s.out ↔ p) ∧ (rev a ∈ s.inc ↔ q))
  · exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_iInter fun _ => loc v i
  · exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun b =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      two (v,level n b) (v * edge b,level n b) (fun s => b ∈ s.1.out ↔ b ∈ s.2.inc)

theorem guard_exists (hn : 2 ≤ n) (a : Slot) (p q : Prop) (sep : p → ¬q) :
    ∃ x : Raw, ∀ z : Raw, (∀ v, Away a v → ∀ i, z (v,i) = x (v,i)) →
      Guard n a z ∧ ∀ t, Good n a p q z t := by
  obtain ⟨x,g,ho,hi,h⟩ := guarded hn a p q sep
  refine ⟨x.val,fun z e => ⟨g.transfer e,?_⟩⟩
  intro t
  constructor
  · intro _
    rw [Status,e 1 (away_one _)]
    exact ⟨ho,hi⟩
  · intro v hv i _
    rw [Local,e v hv i]
    have f := x.property i
    refine ⟨f.sizes _,f.valid _,f.sep _,fun pos inc u hu => ?_⟩
    rw [e _ (h v hv _ pos inc u hu),f.landing v pos inc u hu]
  · intro v hv b hb _ _
    rw [Link,e v hv,e _ hb]
    exact (x.property _).linked _ _

theorem good_link (l : ∀ t, Good n a p q z t)
    (r : ∀ t, Good n (rev a) q p (across a z) t) {v : Γ} (hv : Away a v) (b : Slot) :
    Link n z v b := by
  by_cases h : Away a (v * edge b)
  · exact (l _).edges v hv b h (le_max_left _ _) (le_max_right _ _)
  obtain ⟨rfl,rfl⟩ := hv.exit h
  have e := ((r _).status le_rfl).2
  simp only [rev_rev,rev_level,across,translate,mul_one] at e
  rw [Link,one_mul]
  exact ((l _).status le_rfl).1.trans e.symm

theorem glued (l : ∀ t, Good n a p q z t)
    (r : ∀ t, Good n (rev a) q p (across a z) t) : z ∈ Limit n (plan n) := by
  have star (v : Γ) (i : ℕ) : Local n z v i := by
    by_cases hv : Away a v
    · exact (l _).stars v hv i le_rfl
    have e := (r _).stars _ ((away_opposite a v).mpr hv) i le_rfl
    simpa only [Local,Rule.target,across,translate,edge_rev,← mul_assoc,
      mul_inv_cancel,one_mul] using e
  have link (v : Γ) (b : Slot) : Link n z v b := by
    by_cases hv : Away a v
    · exact good_link l r hv b
    have e := good_link r (by simpa only [back,rev_rev]) ((away_opposite a v).mpr hv) b
    simpa only [Link,across,translate,edge_rev,← mul_assoc,mul_inv_cancel,one_mul] using e
  intro i
  refine ⟨fun v => (star v i).1,fun v => (star v i).2.1,fun v => (star v i).2.2.1,
    ?_,fun v => (star v i).2.2.2⟩
  intro v b
  by_cases hb : b ∈ (plan n i).slots
  · rw [← level_eq hb]
    exact link v b
  exact iff_of_false (fun h => hb ((star v i).2.1.1 h))
    (fun h => hb ((star _ i).2.1.2 h))

end Paper7.Recurrent.Game
