import Paper7.RecurrentHeight
import Paper7.RecurrentFull

/-! # Paper 7 §5.2. Internal edges and target closure

A finite patch was collected using words, with no prohibition on
cancellations or coincident vertices. After passing to actual vertices
the reduced path to each vertex still has both endpoint stars for every
edge it uses. Every internal edge is therefore prescribed at both ends.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent
variable {n i j : ℕ} {F : Patch}

def Site (F : Patch) (v : Γ) (i : ℕ) := ∃ w, (w,i) ∈ F ∧ FreeGroup.mk w = v

theorem Site.vertex {v : Γ} (h : Site F v i) : v ∈ vertices F := by
  obtain ⟨w,hw,rfl⟩ := h
  exact Finset.mem_image.mpr ⟨(w,i),hw,rfl⟩

theorem Site.lower {v : Γ} (h : Site F v i) {p : Plan} (cl : Complete p F) (lt : j ≤ i) :
    Site F v j := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨w,cl.down _ hw _ lt,rfl⟩

theorem Site.from_target {v : Γ} (h : Site F v i) {p : Plan} (cl : Complete p F)
    {q} (hq : q ∈ (p i).patch) : Site F (v * FreeGroup.mk q.1) q.2 := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨w ++ q.1,cl.includeTargets (w,i) hw q hq,rfl⟩

theorem Site.earlier {v : Γ} (h : Site (plan n j).patch v i) : i < j := by
  obtain ⟨w,hw,_⟩ := h
  exact (older n j _ hw).1

def Trace (n : ℕ) (F : Patch) (v : Γ) :=
  ∀ (w : Word) (a : Slot), w ++ [a] <+: v.toWord →
    Site F (FreeGroup.mk w) (level n a) ∧ Site F (FreeGroup.mk (w++[a])) (level n a)

theorem reduced_step (v : Γ) (a : Slot) :
    (v * edge a).toWord =
      if v.toWord.getLast? = some (rev a) then v.toWord.dropLast
      else v.toWord ++ [a] := by
  obtain ⟨c,b⟩ := a
  rw [edge,FreeGroup.toWord_mul_mk_eq,List.concat_eq_append]
  rfl

theorem traces {w : Word} (h : Reach (plan n) F w) : Trace n F (FreeGroup.mk w) := by
  induction h with
  | root =>
    intro u a hu
    rw [← FreeGroup.one_eq_mk,FreeGroup.toWord_one] at hu
    simp at hu
  | @step v b i _ slot hv hs ih =>
    intro u a hu
    rw [show FreeGroup.mk (v++[b]) = FreeGroup.mk v * edge b from rfl,reduced_step] at hu
    split at hu
    · exact ih _ _ (hu.trans (List.dropLast_prefix _))
    · by_cases len : (u++[a]).length ≤ (FreeGroup.mk v).toWord.length
      · apply ih
        rw [List.prefix_iff_eq_take] at hu ⊢
        rw [List.take_append_of_le_length len] at hu
        exact hu
      · have e := hu.eq_of_length_le (by simp at len ⊢; omega)
        have eq := List.append_inj e (by have h := congrArg List.length e; simpa using h)
        have eu := eq.1
        obtain rfl : a = b := List.cons.inj eq.2 |>.1
        rw [level_eq slot,eu,FreeGroup.mk_toWord,← FreeGroup.mul_mk,FreeGroup.mk_toWord]
        exact ⟨⟨v,hv,rfl⟩,⟨v++[a],hs,rfl⟩⟩

theorem trace_vertex (cl : Complete (plan n) F) {v : Γ} (hv : v ∈ vertices F) :
    Trace n F v := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  exact traces (cl.path _ hx)

theorem internal (cl : Complete (plan n) F) (v : Γ) (a : Slot)
    (hv : v ∈ vertices F) (hw : v * edge a ∈ vertices F) :
    Site F v (level n a) ∧ Site F (v * edge a) (level n a) := by
  by_cases h : v.toWord.getLast? = some (rev a)
  · let u := v.toWord.dropLast
    have e : u ++ [rev a] = v.toWord := List.dropLast_append_getLast? _ h
    have hu : FreeGroup.mk u = v * edge a := by
      rw [← FreeGroup.mk_toWord (x := v)]
      conv => rhs; lhs; rw [← e]
      rw [← FreeGroup.mul_mk,show FreeGroup.mk [rev a] = (edge a)⁻¹ from edge_rev a,
        inv_mul_cancel_right]
    have a' := trace_vertex cl hv u (rev a) (by rw [e])
    rwa [rev_level,e,FreeGroup.mk_toWord,hu,and_comm] at a'
  · have e : v.toWord ++ [a] = (v * edge a).toWord :=
      (by rw [reduced_step,ite_eq_right h])
    have b := trace_vertex cl hw v.toWord a (by rw [e])
    rwa [e,FreeGroup.mk_toWord,FreeGroup.mk_toWord] at b

theorem target_realized (hn : 2 ≤ n) (pos : 0 < j) :
    ∃ x : Z n, (plan n j).target x.val 1 := by
  obtain ⟨x⟩ := nonempty hn
  have ht : Through n (plan n) j (plan n j).witness := by
    rw [witness_eq _ _ pos]
    exact chosen _ ⟨x.val,fun i _ => x.property i⟩
  obtain ⟨y,eq⟩ := extend_all hn ht
  refine ⟨y,fun q h => ?_⟩
  rw [one_mul]
  exact eq _ (older n j q h).2 _ (older n j q h).1

theorem target_interior (x : Z n) (hit : (plan n j).target x.val 1)
    {v : Γ} (site : Site (plan n j).patch v i) (pos : 0 < i)
    (inc : (x.val (v,i)).inc.Nonempty) :
    ∀ q ∈ (plan n i).patch, Site (plan n j).patch (v * FreeGroup.mk q.1) q.2 ∧
      (plan n j).witness (v * FreeGroup.mk q.1,q.2) =
        (plan n i).witness (FreeGroup.mk q.1,q.2) := by
  intro q h
  have covered := site.from_target (complete n j) h
  refine ⟨covered,?_⟩
  obtain ⟨w,hw,e⟩ := covered
  have eq := hit _ hw
  rw [one_mul,e] at eq
  exact eq.symm.trans ((x.property i).landing v pos inc q h)

end Paper7.Recurrent
