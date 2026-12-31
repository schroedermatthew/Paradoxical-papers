import Paper7.BinaryWordsBase

/-! # Paper 7, §15.5. Reading positive counts as actual word occurrences -/

noncomputable section
open Function Set Classical Paper7.Threshold
namespace Paper7.TreeGame.Fine.Choice
open Short
open scoped Paper7.TreeGame.Fine

variable {f : X 2 → X 2} (s : Choice 2 3 f)

theorem read_U {t : W} {x : X 2} (h : 0 < s.U t x) : s.w x = t := by
  change 0 < (if s.w x = t then (1 : ℤ) else 0) at h
  split at h
  · assumption
  omega

theorem read_first {t : W} {i x} (h : 0 < s.U t x) (e : fst t = some i) :
    s.Traverses 2 i x := by
  have q := s.read_U h
  rcases t with ⟨w,hw⟩
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,w⟩⟩⟩⟩
  · contradiction
  · contradiction
  · contradiction
  · have ec : c = i := Option.some.inj e
    subst c
    exact ⟨x,[a,b],[],by rw [q]; rfl,run_nil _,rfl⟩
  simp only [List.length_cons] at hw
  omega

theorem read_middle {t : W} {i x} (h : 0 < s.V t x) (e : mid t = some i) :
    ∃ c z b, (s.w z).val = [c] ++ i :: b ∧ run b z = x ∧ lst t = some c := by
  have q : s.w (go (fst t) x) = t := s.read_U h
  rcases t with ⟨w,hw⟩
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,w⟩⟩⟩⟩
  · contradiction
  · contradiction
  · have eb : b = i := Option.some.inj e
    subst b
    change s.w x = _ at q
    exact ⟨a,x,[],by rw [q]; rfl,run_nil _,rfl⟩
  · have eb : b = i := Option.some.inj e
    subst b
    change s.w (turn c x) = _ at q
    exact ⟨a,turn c x,[c],by rw [q]; rfl,by rw [run_cons,run_nil,invol],rfl⟩
  simp only [List.length_cons] at hw
  omega

theorem read_last {t : W} {i x} (h : 0 < s.Wt t x) (e : lst t = some i) :
    s.Traverses 0 i x := by
  have q : s.w (go (fst t) (go (mid t) x)) = t := s.read_U h
  rcases t with ⟨w,hw⟩
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,w⟩⟩⟩⟩
  · contradiction
  · have ea : a = i := Option.some.inj e
    subst a
    change s.w x = _ at q
    exact ⟨x,[],[],by rw [q]; rfl,run_nil _,rfl⟩
  · have ea : a = i := Option.some.inj e
    subst a
    change s.w (turn b x) = _ at q
    exact ⟨turn b x,[],[b],by rw [q]; rfl,by rw [run_cons,run_nil,invol],rfl⟩
  · have ea : a = i := Option.some.inj e
    subst a
    change s.w (turn c (turn b x)) = _ at q
    exact ⟨turn c (turn b x),[],[b,c],by rw [q]; rfl,
      by rw [run_cons,run_cons,run_nil,invol,invol],rfl⟩
  simp only [List.length_cons] at hw
  omega

theorem read_count {k : W → Option (Palette 2)} {u : W → X 2 → ℤ} {i x}
    (h : 0 < count k u i x) : ∃ t, 0 < u t x ∧ k t = some i := by
  by_contra! no
  apply (not_lt_of_ge (show count k u i x ≤ 0 from ?_)) h
  apply Finset.sum_nonpos
  intro t _
  unfold part
  split
  · rename_i he
    split
    · exact le_rfl
    exact le_of_not_gt (fun ht => no t ht he)
  exact le_rfl

theorem add_count {k : W → Option (Palette 2)} {u : W → X 2 → ℤ}
    (hu : ∀ t x, 0 ≤ u t x) {t : W} {x : X 2} {i}
    (h : 0 < u t x) (hk : k t = some i) (ha : turn i x ≠ x) : 0 < count k u i x := by
  have pos : 0 < part (k t) (u t) i x := by simp [part,hk,ha,h]
  exact pos.trans_le (Finset.single_le_sum (f := fun t => part (k t) (u t) i x)
    (fun a _ => by unfold part; split_ifs <;> first | exact le_rfl | exact hu _ _)
    (Finset.mem_univ t))

variable (hi : Injective f)

theorem pos_F {i x} (h : 0 < (s.binaryData hi).F i x) : s.Traverses 2 i x := by
  obtain ⟨t,h,e⟩ := read_count (k := fst) (u := s.U) h
  exact s.read_first h e

theorem pos_M {i x} (h : 0 < (s.binaryData hi).M i x) : s.Traverses 1 i x := by
  obtain ⟨t,h,e⟩ := read_count (k := mid) (u := s.V) h
  obtain ⟨c,z,b,q,hz,_⟩ := s.read_middle h e
  exact ⟨z,[c],b,q,hz,rfl⟩

theorem pos_L {i x} (h : 0 < (s.binaryData hi).L i x) : s.Traverses 0 i x := by
  obtain ⟨t,h,e⟩ := read_count (k := lst) (u := s.Wt) h
  exact s.read_last h e

theorem live (hs : s.Normal) {k i x} (h : s.Traverses k i x) : turn i x ≠ x := by
  obtain ⟨z,a,b,e,rfl,_⟩ := h
  exact hs.1 _ _ _ _ e

end Paper7.TreeGame.Fine.Choice
