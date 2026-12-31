import Paper8.ExampleBoundary

/-! §10.1. The word map gives a homeomorphism with all infinite
reduced words. The one-letter rules specify the group action. -/

noncomputable section
open Paper8.Plane
namespace Paper8.Ends

abbrev Words := {w : ℕ → Letter // ∀ n, w (n+1) ≠ flip (w n)}
def word (x : Space) : Words := ⟨read x,reduced x⟩

theorem prepend (x : Space) (l : Letter) (h : read x 0 ≠ flip l) :
    read (step l • x) 0 = l ∧ ∀ n, read (step l • x) (n+1) = read x n := by
  have he := cons x l h
  exact ⟨he,fun n => by rw [tail _ l he,inv_smul_smul]⟩

theorem cancel (x : Space) (l : Letter) (h : read x 0 = flip l) (n : ℕ) :
    read (step l • x) n = read x (n+1) := by
  rw [tail x (flip l) h,reverse,inv_inv]

private def Respects (g : Q) : Prop := ∀ x y, read x = read y → read (g • x) = read (g • y)

private theorem letter_respects (l : Letter) : Respects (step l) := by
  intro x y he
  by_cases h : read x 0 = flip l
  · have h' : read y 0 = flip l := by rw [← he,h]
    exact funext fun n => by rw [cancel x l h,cancel y l h',he]
  · have h' : read y 0 ≠ flip l := by rwa [← he]
    funext n
    cases n with
    | zero => exact (prepend x l h).1.trans (prepend y l h').1.symm
    | succ n => rw [(prepend x l h).2,(prepend y l h').2,he]

private theorem respects (g : Q) : Respects g := by
  obtain ⟨w,rfl⟩ := freeEquiv.surjective g
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; intro x y h; simpa using h
  | of i => exact letter_respects (i,true)
  | inv_of i _ =>
    rw [map_inv]
    change Respects (step (i,true))⁻¹
    rw [← reverse]
    exact letter_respects _
  | mul a b ha hb =>
    rw [map_mul]
    intro x y h
    rw [mul_smul,mul_smul]
    exact ha _ _ (hb _ _ h)

theorem word_injective : Function.Injective word := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  funext g
  have eq := congrFun (respects g⁻¹ x y (congrArg Subtype.val h)) 0
  change dir (g⁻¹ • x) 1 = dir (g⁻¹ • y) 1 at eq
  rw [translate,translate,inv_inv,mul_one] at eq
  exact eq

private theorem start (l : Letter) : ∃ x, read x 0 = l := by
  let x := Classical.arbitrary Space
  by_cases h : read x 0 = flip l
  · let j := (if l.1 = 0 then 1 else 0 : Fin 2)
    have hj : j ≠ l.1 := by unfold j; split <;> omega
    have e : read x 0 ≠ flip (j,true) := by
      rw [h]
      exact fun eq => hj (congrArg Prod.fst eq.symm)
    have h' : read (step (j,true) • x) 0 ≠ flip l := by
      rw [(prepend x _ e).1]
      exact fun eq => hj (congrArg Prod.fst eq)
    exact ⟨_,(prepend _ l h').1⟩
  · exact ⟨_,(prepend x l h).1⟩

private theorem realize (n : ℕ) (w : Words) : ∃ x, ∀ i ≤ n, read x i = w.val i := by
  induction n generalizing w with
  | zero =>
    obtain ⟨x,h⟩ := start (w.val 0)
    exact ⟨x,fun i hi => by obtain rfl := Nat.eq_zero_of_le_zero hi; exact h⟩
  | succ n ih =>
    let v : Words := ⟨fun i => w.val (i+1),fun i => w.property (i+1)⟩
    obtain ⟨x,hx⟩ := ih v
    have h : read x 0 ≠ flip (w.val 0) := by rw [hx 0 (Nat.zero_le _)]; exact w.property 0
    refine ⟨step (w.val 0) • x,?_⟩
    intro i hi
    cases i with
    | zero => exact (prepend x _ h).1
    | succ i => rw [(prepend x _ h).2]; exact hx i (Nat.le_of_succ_le_succ hi)

theorem word_surjective : Function.Surjective word := by
  intro w
  have hc : IsClosed (Set.range read) := (isCompact_range read_cont).isClosed
  have mem : w.val ∈ closure (Set.range read) := by
    apply mem_closure_iff.mpr
    intro U ho hw
    obtain ⟨F,V,hV,sub⟩ := isOpen_pi_iff.mp ho w.val hw
    obtain ⟨x,hx⟩ := realize (F.sup id) w
    refine ⟨read x,sub ?_,x,rfl⟩
    intro i hi
    rw [hx i (Finset.le_sup (f := id) hi)]
    exact (hV i hi).2
  rw [hc.closure_eq] at mem
  obtain ⟨x,he⟩ := mem
  exact ⟨x,Subtype.ext he⟩

def boundary : Space ≃ₜ Words :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective word ⟨word_injective, word_surjective⟩)
    (read_cont.subtype_mk _)

end Paper8.Ends
