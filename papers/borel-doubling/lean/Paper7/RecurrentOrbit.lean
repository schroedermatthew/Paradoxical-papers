import Mathlib.Dynamics.Minimal
import Paper7.RecurrentFull

/-! # Paper 7 §5.2. Every orbit meets every requested cylinder

A realized finite request persists until a scheduled stage after its
last generator and last observed level. Then every vertex has a single
outgoing arrow of that level, and every such arrow lands in the request.
-/

noncomputable section
open Set Function Classical TopologicalSpace
namespace Paper7.Recurrent
variable {n j : ℕ} {p : Plan}

instance : MulAction Γ (Space n p) where
  smul g z := ⟨translate z.val g⁻¹,fun i => (z.property i).translate _⟩
  one_smul x := by
    apply Subtype.ext
    change translate x.val (1 : Γ)⁻¹ = x.val
    ext a
    simp [translate]
  mul_smul g h x := by
    apply Subtype.ext
    change translate x.val (g*h)⁻¹ = translate (translate x.val h⁻¹) g⁻¹
    ext a
    simp [translate,mul_assoc]

@[simp] theorem shift (z : Space n p) (g : Γ) (v : Γ) (i : ℕ) :
    (g • z).val (v,i) = z.val (g⁻¹*v,i) := rfl

instance : ContinuousConstSMul Γ (Space n p) where
  continuous_const_smul g := by
    apply Continuous.subtype_mk
    exact continuous_pi fun a => (continuous_apply (g⁻¹*a.1,a.2)).comp
      (show Continuous (fun z : Space n p => z.val) from continuous_subtypeVal)

theorem eventually_fits (q : Request) :
    ∃ k : ℕ, ∀ j ≥ k, q.fitsAt j (plan n j).start := by
  let weight := fun a : (Word × ℕ) × Star =>
    a.1.2 + a.1.1.toFinset.sup Prod.fst
  refine ⟨q.sup weight + 1,fun j hj a ha => ?_⟩
  have h : weight a ≤ q.sup weight := Finset.le_sup ha
  unfold weight at h hj
  refine ⟨by omega,?_⟩
  intro s hs
  have h' : s.1 ≤ a.1.1.toFinset.sup Prod.fst :=
    Finset.le_sup (List.mem_toFinset.mpr hs)
  have b : j ≤ (plan n j).start := (start_strict n).id_le j
  omega

theorem scheduled_request (q : Request) :
    ∃ j > 0, request j (plan n j).start = q := by
  obtain ⟨k,hk⟩ := eventually_fits (n := n) q
  obtain ⟨j,hj,e⟩ := scheduled_late q (k+1)
  exact ⟨j,by omega,by rw [request,e,ite_eq_left (hk _ (by omega))]⟩

theorem served {q : Request} {z : Space n (plan n)} (h : q.holds z.val) (pos : 0 < j)
    (req : request j (plan n j).start = q) :
    (∀ a ∈ q, a.1 ∈ (plan n j).patch) ∧ q.holds (plan n j).witness := by
  subst q
  constructor
  · intro a ha
    rw [patch_eq _ _ pos]
    exact Request.cover (request_fits _ _) _ ha
  · rw [witness_eq _ _ pos]
    exact chosen_holds ⟨z.val,fun i _ => z.property i,h⟩

theorem departures (x : Space n p) (pos : 0 < j) (v : Γ) :
    ∃! a : Slot, a ∈ (x.val (v,j)).out := by
  have h := (x.property j).sizes v
  rw [counts,ite_eq_right pos.ne'] at h
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h
  exact ⟨a,by rw [ha]; simp,fun y hy => Finset.mem_singleton.mp (ha ▸ hy)⟩

theorem visit_target (x : Space n p) (pos : 0 < j) (v : Γ) :
    ∃ a ∈ (x.val (v,j)).out, (p j).target x.val (v * edge a) := by
  obtain ⟨a,ha,_⟩ := departures x pos v
  exact ⟨a,ha,(x.property j).landing _ pos ⟨a,((x.property j).linked v a).mp ha⟩⟩

/-- In particular the same level works for all roots of all trees. -/
theorem recurrence {q : Request} {z : Space n (plan n)} (h : q.holds z.val) :
    ∃ j > 0, ∀ (x : Space n (plan n)) (v : Γ),
      ∃ a ∈ (x.val (v,j)).out, q.holds (((v * edge a)⁻¹ • x).val) := by
  obtain ⟨j,pos,req⟩ := scheduled_request (n := n) q
  obtain ⟨sub,e⟩ := served h pos req
  refine ⟨j,pos,fun x v => ?_⟩
  obtain ⟨a,ha,hit⟩ := visit_target x pos v
  refine ⟨a,ha,fun b hb => ?_⟩
  rw [shift,inv_inv]
  exact (hit _ (sub b hb)).trans (e b hb)

theorem finite_return (x z : Space n (plan n)) (I : Finset (Γ × ℕ)) :
    ∃ g : Γ, ∀ a ∈ I, (g • x).val a = z.val a := by
  let w : Γ → Word := Function.surjInv word_surj
  have ew (g : Γ) : FreeGroup.mk (w g) = g := Function.surjInv_eq word_surj g
  let f := fun a : Γ × ℕ => ((w a.1,a.2),z.val a)
  let q := I.image f
  have hz : Request.holds q z.val := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    simp only [f,ew]
  obtain ⟨j,_,hit⟩ := recurrence (z := z) hz
  obtain ⟨a,_,hq⟩ := hit x 1
  refine ⟨(1 * edge a)⁻¹,fun b hb => ?_⟩
  simpa only [f,ew] using hq (f b) (Finset.mem_image_of_mem f hb)

instance minimal : MulAction.IsMinimal Γ (Space n (plan n)) := by
  constructor
  intro x
  apply dense_iff_inter_open.mpr
  rintro O op ⟨z,hz⟩
  obtain ⟨U,ou,rfl⟩ := isOpen_induced_iff.mp op
  obtain ⟨I,u,hu,sub⟩ := (isOpen_pi_iff.mp ou) _ hz
  obtain ⟨g,hg⟩ := finite_return x z I
  refine ⟨g • x,sub ?_,⟨g,rfl⟩⟩
  intro a ha
  change (g • x).val a ∈ u a
  rw [hg a ha]
  exact (hu a ha).2

end Paper7.Recurrent
