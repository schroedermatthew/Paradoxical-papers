import Paper2.Named

/-!
The local input in Lemmas 4 and 8 can be stated without reference to
walks. Each of the old partial moves already comes with a total extension.
Extend the current matching by swapping the two clopens and fixing the
complement, and list all words up to the required length in those maps.
Avoiding the full list also avoids the paths left after deletion.
-/

noncomputable section
open Classical TopologicalSpace
namespace Paper2.Graph.Named
open Preserving.Extension
variable {V I Q : Type*} [TopologicalSpace V] {G : Presentation V I}
  {A B : Set V} {μ : Set A → Q} {ν : Set B → Q}

def exchange (f : A ≃ₜ B) (x : V) : V :=
  if hx : x ∈ A then (f ⟨x,hx⟩).val
  else if hy : x ∈ B then (f.symm ⟨x,hy⟩).val else x

theorem from_left (f : A ≃ₜ B) (x : A) : exchange f x.val = (f x).val := by
  simp [exchange,x.property]

theorem from_right (hd : Disjoint A B) (f : A ≃ₜ B) (y : B) :
    exchange f y.val = (f.symm y).val := by
  have hn : y.val ∉ A := fun h => Set.disjoint_left.mp hd h y.property
  simp [exchange,hn,y.property]

theorem exchange_invol (hd : Disjoint A B) (f : A ≃ₜ B) :
    Function.Involutive (exchange f) := by
  intro x
  by_cases hx : x ∈ A
  · rw [from_left f ⟨x,hx⟩,from_right hd,f.symm_apply_apply]
  by_cases hy : x ∈ B
  · rw [from_right hd f ⟨x,hy⟩,from_left,f.apply_symm_apply]
  simp [exchange,hx,hy]

theorem exchange_continuous (ha : IsClopen A) (hb : IsClopen B)
    (hd : Disjoint A B) (f : A ≃ₜ B) : Continuous (exchange f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ A
  · have hl : ContinuousOn (exchange f) A := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtypeVal.comp f.continuous).congr (fun z => (from_left f z).symm)
    exact hl.continuousAt (ha.2.mem_nhds hx)
  by_cases hy : x ∈ B
  · have hr : ContinuousOn (exchange f) B := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtypeVal.comp f.symm.continuous).congr
        (fun z => (from_right hd f z).symm)
    exact hr.continuousAt (hb.2.mem_nhds hy)
  have hout : ContinuousOn (exchange f) (A ∪ B)ᶜ := by
    apply continuousOn_id.congr
    intro y h
    have ha' : y ∉ A := fun h' => h (.inl h')
    have hb' : y ∉ B := fun h' => h (.inr h')
    simp [exchange,ha',hb']
  exact hout.continuousAt ((ha.union hb).compl.2.mem_nhds (by simp [hx,hy]))

def swapMap (ha : IsClopen A) (hb : IsClopen B) (hd : Disjoint A B) (f : A ≃ₜ B) :
    V ≃ₜ V where
  toFun := exchange f
  invFun := exchange f
  left_inv := exchange_invol hd f
  right_inv := exchange_invol hd f
  continuous_toFun := exchange_continuous ha hb hd f
  continuous_invFun := exchange_continuous ha hb hd f

def words (S : Finset (V ≃ₜ V)) : ℕ → Finset (V ≃ₜ V)
  | 0 => {Homeomorph.refl V}
  | n+1 => insert (Homeomorph.refl V)
      ((S ×ˢ words S n).image fun p => p.1.trans p.2)

theorem id_mem (S : Finset (V ≃ₜ V)) (n : ℕ) : Homeomorph.refl V ∈ words S n := by
  cases n <;> simp [words]

theorem word_of_path {f : Preserving μ ν} {S : Finset (V ≃ₜ V)}
    (letters : ∀ e : Dart G A B, (family μ ν step).present f e →
      ∃ g ∈ S, g (src e) = dst e)
    {e d : Dart G A B} {a : List (Dart G A B)} {n : ℕ}
    (hchain : (e :: (a ++ [d])).IsChain step)
    (hused : (family μ ν step).Uses f a) (hn : a.length ≤ n) :
    ∃ g ∈ words S n, g (dst e) = src d := by
  induction a generalizing e n with
  | nil =>
    exact ⟨_,id_mem S n,(List.isChain_cons_cons.mp hchain).1.1⟩
  | cons x a ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      obtain ⟨ht,hc⟩ := List.isChain_cons_cons.mp hchain
      obtain ⟨r,hr,he⟩ := letters x (hused x (by simp))
      obtain ⟨g,hg,hx⟩ := ih hc (fun y hy => hused y (List.mem_cons_of_mem _ hy))
        (Nat.le_of_succ_le_succ hn)
      refine ⟨r.trans g,?_,?_⟩
      · rw [words]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(r,g),Finset.mem_product.mpr ⟨hr,hg⟩,rfl⟩)
      · change g (r (dst e)) = src d
        rw [ht.1,he,hx]

/-- Every forbidden short return is on one of finitely many graphs.
This list depends on the current map and length, and works for every cell. -/
theorem finite_graphs [Finite I] (G : Presentation V I) (ha : IsClopen A)
    (hb : IsClopen B) (hd : Disjoint A B) (f : Preserving μ ν) (n : ℕ) :
    ∃ H : Finset (V ≃ₜ V), ∀ U x y, shortReturn (step (G := G)) f n U x y →
      ∃ g ∈ H, g x.val = y.val := by
  let S := insert (swapMap ha hb hd f.map) (Set.finite_range G.turn).toFinset
  have letters : ∀ e : Dart G A B, (family μ ν step).present f e →
      ∃ g ∈ S, g (src e) = dst e := by
    rintro (⟨i,x,hx⟩ | ⟨b,x,y⟩) h
    · exact ⟨G.turn i,Finset.mem_insert_of_mem
        (by rw [Set.Finite.mem_toFinset]; exact ⟨i,rfl⟩),rfl⟩
    change f.map x = y at h
    subst y
    refine ⟨swapMap ha hb hd f.map,Finset.mem_insert_self _ _,?_⟩
    cases b
    · exact (from_right hd f.map (f.map x)).trans (congrArg Subtype.val (f.map.symm_apply_apply x))
    · exact from_left f.map x
  let L := words S (n-1)
  refine ⟨L ∪ L.image Homeomorph.symm,?_⟩
  rintro U x y ⟨b,a,_,hn,hc,hu,_⟩
  obtain ⟨g,hg,he⟩ := word_of_path letters hc hu hn
  cases b
  · exact ⟨g,Finset.mem_union_left _ hg,he⟩
  · change g y.val = x.val at he
    exact ⟨g.symm,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg),
      g.symm_apply_eq.mpr he.symm⟩

/-- A purely local hypothesis about paired partitions and a finite set
of forbidden homeomorphisms. There is no graph or cycle condition here. -/
def LocalAvoidance (μ : Set A → Q) (ν : Set B → Q) : Prop :=
  ∀ f : Preserving μ ν, ∀ U : Set A, IsClopen U →
    ∀ m (W : Fin m → Clopens A), (∀ i, W i ≠ ⊥) → (∀ x, ∃ i, x ∈ W i) →
      Pairwise (fun i j => Disjoint (W i) (W j)) → ∀ H : Finset (V ≃ₜ V),
      ∃ g ∈ Preserving.paired f W, (∀ x ∉ U, g.map x = f.map x) ∧
        ∀ x ∈ U, ∀ r ∈ H, r x.val ≠ (g.map x).val

theorem LocalAvoidance.canAvoid [Finite I] (G : Presentation V I)
    (ha : IsClopen A) (hb : IsClopen B) (hd : Disjoint A B)
    (h : LocalAvoidance μ ν) : CanAvoid μ ν (step (G := G)) := by
  intro f n _ U hU m W hw hc hp
  obtain ⟨H,hH⟩ := finite_graphs G ha hb hd f n
  obtain ⟨g,hg,hfix,havoid⟩ := h f U hU m W hw hc hp H
  refine ⟨g,hg,hfix,fun x hx he => ?_⟩
  obtain ⟨r,hr,hy⟩ := hH _ _ _ he
  exact havoid x hx r hr hy

end Paper2.Graph.Named
