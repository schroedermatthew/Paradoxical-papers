import Paper5.GroveExist
import Paper5.GroveLinks

/-!
# Independent changes of bits on distinct components

Root each selected tree at the initial vertex of its marked edge.
Sliding that stop by one edge reverses just that edge. All other
components retain their initial choices.
-/

noncomputable section
namespace Paper5.Grove.Family
open Classical Finset
variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (F : Family Γ X L)
local notation "W" => V Γ L

theorem rooted_tails (T : Finset (Edge Γ L)) (x : X)
    (active : ∀ e ∈ T, F.edge x e.1 e.2)
    (apart : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → ¬ F.Linked x e.1 f.1) :
    ∃ z : F.Stopped, z.val.1 = x ∧ ∀ e ∈ T, e.1 ∈ F.stops z := by
  choose a good roots using F.rooted x
  let candidates (v : W) := {e ∈ T | F.Linked x e.1 v}
  let pick (A : Finset (Edge Γ L)) : Option W :=
    if h : A.Nonempty then some h.choose.1 else none
  let root (v : W) := pick (candidates v)
  have same {v w : W} (h : F.adj x v w) : root v = root w := by
    apply congrArg pick
    ext e
    exact mem_filter.trans ((and_congr Iff.rfl
      ⟨fun t => t.edge h,fun t => t.edge (F.adj_symm h)⟩).trans mem_filter.symm)
  have special (e) (he : e ∈ T) : root e.1 = some e.1 := by
    have h : (candidates e.1).Nonempty := ⟨e,mem_filter.mpr ⟨he,.self⟩⟩
    have eq : h.choose = e := by
      obtain ⟨t,l⟩ := mem_filter.mp h.choose_spec
      exact by_contra fun ne => apart _ t _ he ne l
    unfold root pick
    rw [dite_eq_left h,eq]
  let b (v) := a (root v) v
  have ok (v) : F.ClosedAt x b v := by
    refine ⟨(good (root v) v).1,fun w hw => ?_⟩
    unfold b
    rw [← same hw]
    exact (good (root v) v).2 w hw
  refine ⟨⟨(x,b),ok⟩,rfl,fun e he => ?_⟩
  exact ⟨⟨_,active _ he⟩,(roots (root e.1) e.1).mpr (.inl (special e he).symm)⟩

theorem slide_bit {z : F.Stopped} {e f : Edge Γ L} (hv : e.1 ∈ F.stops z)
    (he : F.edge z.val.1 e.1 e.2) (ne : f ≠ e) :
    F.bit f (F.slide hv (.inl he)) = F.bit f z := by
  rw [F.bit_apply,F.bit_apply]
  change (if F.edge z.val.1 f.1 f.2 ∧ flipped z.val.2 e.1 e.2 f.1 ≠ some f.2 then 1 else 0) = _
  by_cases h : f.1 = e.1
  · have t : e.2 ≠ f.2 := fun t => ne (Prod.ext h t.symm)
    simp [flipped,h,hv.2,t]
  by_cases k : f.1 = e.2
  · have l : z.val.2 e.2 = some e.1 :=
      Step.head ⟨.inl he,by simp [hv.2]⟩ z.property
    by_cases a : f.2 = e.1
    · simp [k,a,F.asymm he]
    simp [flipped,k,l,Ne.symm a,(F.adj_ne (.inl he)).symm]
  simp [flipped,h,k]

theorem flip_from (T : Finset (Edge Γ L)) (b : Edge Γ L → Bool) (z : F.Stopped)
    (active : ∀ e ∈ T, F.edge z.val.1 e.1 e.2)
    (apart : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → e.1 ≠ f.1)
    (roots : ∀ e ∈ T, e.1 ∈ F.stops z) :
    ∃ y : F.Stopped, y.val.1 = z.val.1 ∧
      (∀ e ∈ T, F.bit e y = ((b e).toNat : ℤ)) ∧
      (∀ e ∉ T, F.bit e y = F.bit e z) := by
  induction T using Finset.induction_on generalizing z with
  | empty => exact ⟨z,rfl,by simp,by simp⟩
  | @insert e U hn ih =>
    have hv := roots e (mem_insert_self _ _)
    have he := active e (mem_insert_self _ _)
    obtain ⟨w,wx,bit,out,keep⟩ : ∃ w : F.Stopped, w.val.1 = z.val.1 ∧
        F.bit e w = ((b e).toNat : ℤ) ∧ (∀ f, f ≠ e → F.bit f w = F.bit f z) ∧
        ∀ f ∈ U, f.1 ∈ F.stops w := by
      cases ho : b e with
      | true =>
        exact ⟨z,rfl,by simp [F.bit_apply,he,hv.2],fun _ _ => rfl,
          fun f hf => roots f (mem_insert_of_mem hf)⟩
      | false =>
        refine ⟨F.slide hv (.inl he),rfl,?_,fun f ne => F.slide_bit hv he ne,fun f hf => ?_⟩
        · simp [F.bit_apply,slide,flipped]
        · rw [F.slide_stops hv (.inl he)]
          have ne := apart _ (mem_insert_of_mem hf) e (mem_insert_self _ _)
            (fun eq => hn (eq ▸ hf))
          exact .inr ⟨roots _ (mem_insert_of_mem hf),ne⟩
    obtain ⟨y,hy,ins,ext⟩ := ih w
      (fun f hf => wx.symm ▸ active _ (mem_insert_of_mem hf))
      (fun f hf r hr => apart f (mem_insert_of_mem hf) r (mem_insert_of_mem hr)) keep
    refine ⟨y,hy.trans wx,?_,?_⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl|h
      · exact (ext _ hn).trans bit
      exact ins f h
    · intro f hf
      exact (ext _ fun t => hf (mem_insert_of_mem t)).trans
        (out _ fun eq => hf (mem_insert.mpr (.inl eq)))

theorem flip_bits (T : Finset (Edge Γ L)) (x : X)
    (active : ∀ e ∈ T, F.edge x e.1 e.2)
    (apart : ∀ e ∈ T, ∀ f ∈ T, e ≠ f → ¬ F.Linked x e.1 f.1) :
    ∃ z : (Edge Γ L → Bool) → F.Stopped, (∀ b, (z b).val.1 = x) ∧
      (∀ b, ∀ e ∈ T, F.bit e (z b) = ((b e).toNat : ℤ)) ∧
      (∀ b, ∀ e ∉ T, F.bit e (z b) = F.bit e (z (fun _ => false))) := by
  obtain ⟨w,rfl,roots⟩ := F.rooted_tails T x active apart
  choose z hz ins out using fun b => F.flip_from T b w active
    (fun e he f hf ne eq => apart e he f hf ne (by rw [eq]; exact .self)) roots
  exact ⟨z,hz,ins,fun b e h => (out b e h).trans (out _ e h).symm⟩

end Paper5.Grove.Family
