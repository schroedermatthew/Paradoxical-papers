import Paper8.ExampleFixedPush

/-! §10.1. The nested images of a forward-invariant cylinder shrink
to a single fixed word. All other fixed words must lie in the
exceptional cylinder. -/

noncomputable section
open Paper8.Plane
namespace Paper8.Ends

theorem beginning (a : Letter) : ∃ x, read x 0 = a := by
  have h : a ≠ flip a := separated (fun _ => rfl)
  let w : Words := ⟨fun _ => a,fun _ => h⟩
  obtain ⟨x,hx⟩ := word_surjective w
  exact ⟨x,congrArg (fun y : Words => y.val 0) hx⟩

theorem Push.attracting {g : Q} {a b : Letter} (p : Push g a b) (h : a ≠ b) :
    ∃ x : Space, read x 0 = a ∧ g • x = x ∧
      ∀ y : Space, g • y = y → read y 0 ≠ b → y = x := by
  let A := {x : Space | read x 0 = a}
  let T (n : ℕ) := (fun x : Space => g^n • x) '' A
  have stay (x : Space) (hx : x ∈ A) : g • x ∈ A :=
    p.1 x (fun e => h ((show read x 0 = a from hx).symm.trans e))
  have dec (n : ℕ) : T (n+1) ⊆ T n := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨g • x,stay x hx,by simp only [pow_succ,mul_smul]⟩
  have hzero : T 0 = A := by simp [T]
  have first (n) {x} (hx : x ∈ T n) : read x 0 = a := by
    have mem := antitone_nat_of_succ_le dec (Nat.zero_le _) hx
    rw [hzero] at mem
    exact mem
  have closed : IsClosed A := (local_dir 1).isClosed_fiber a
  have comp (n) : IsCompact (T n) := closed.isCompact.image (continuous_const_smul _)
  have ne (n) : (T n).Nonempty := (show A.Nonempty from beginning a).image _
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T dec ne (comp 0) (fun n => (comp n).isClosed)
  have agree (n : ℕ) : ∀ x ∈ T n, ∀ y ∈ T n, Agree x y n := by
    induction n with
    | zero =>
      intro x hx y hy i hi
      rw [Nat.eq_zero_of_le_zero hi,first _ hx,first _ hy]
    | succ n ih =>
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
      have ha : g^n • u ∈ T n := ⟨u,hu,rfl⟩
      have hb : g^n • v ∈ T n := ⟨v,hv,rfl⟩
      simp only [pow_succ',mul_smul]
      exact p.2 _ _ n (by rwa [first _ ha]) (by rwa [first _ hb]) (ih _ ha _ hb)
  have unique (y : Space) (hy : ∀ n, y ∈ T n) : y = x := by
    apply word_injective
    exact Subtype.ext (funext fun n => agree n y (hy n) x (Set.mem_iInter.mp hx n) n le_rfl)
  refine ⟨x,first 0 (Set.mem_iInter.mp hx 0),unique _ ?_,?_⟩
  · intro n
    obtain ⟨z,hz,he⟩ := Set.mem_iInter.mp hx n
    change g^n • z = x at he
    exact dec n ⟨z,hz,by simp only [pow_succ',mul_smul,he]⟩
  · intro y hy hy'
    have mem : y ∈ A := by
      change read y 0 = a
      simpa only [hy] using p.1 y hy'
    apply unique
    intro n
    refine ⟨y,mem,?_⟩
    change g^n • y = y
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_smul,ih,hy]

end Paper8.Ends
