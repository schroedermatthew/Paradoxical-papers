import Paper9.CutStar

/-! §2.2. Greedy choice of disjoint stars. An occupied point keeps its previous assignment. A rejected star already meets one that was kept. -/

open Set Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut
variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

variable {A B : Set X} {n m : ℕ} 

variable (p : Packing G A B (Fin (n+1)) (Fin n))

def Full (p : Packing G A B (Fin (n+1)) (Fin n)) (f : X → Option G) (z : X) : Prop :=
  ∃ e : Star G n, ∀ i, pt e i z ∈ B ∧ f (pt e i z) = some (e i).1 ∧
    ¬ used p (pt e i z) (e i).2

def Good (p : Packing G A B (Fin (n+1)) (Fin n)) (f : X → Option G) :=
  IsLocallyConstant f ∧ ∀ x g, f x = some g → Full p f (g • x)

def Ext (f h : X → Option G) : Prop := ∀ x g, f x = some g → h x = some g

def Guarded (p : Packing G A B (Fin (n+1)) (Fin n)) (S : Set G) (f : X → Option G) :=
  Good p f ∧ ∀ y g, f y = some g → Words S (2*n) g

variable {S : Set G}

def Reaches (S : Set G) (n : ℕ) (f : X → Option G) (x : X) := ∃ g a : G, Words S (2*n) g ∧ f (g • x) = some a

lemma patch_add [ContinuousConstSMul G X] {e : Star G n} {N : Set X} (u : Patch p e N)
    (d : ∀ i, Words S (2*n) (e i).1)
    {f : X → Option G} (hfg : Guarded p S f) :
    ∃ h, Guarded p S h ∧ Ext f h ∧ ∀ x ∈ N, Reaches S n h x := by
  obtain ⟨hf,short⟩ := hfg
  let O (x : X) := x ∈ N ∧ ∀ i, f (pt e i x) = none
  have lo : IsLocallyConstant O :=
    (test u.1).comp₂ (vector (fun x i => f (pt e i x)) fun _ =>
      hf.1.comp_continuous (continuous_const_smul _)) (fun t v => t ∧ ∀ i, v i = none)
  let P (y : X) (i : Fin (n+1)) := O ((e i).1 • y)
  obtain ⟨j,hj,sel⟩ := pick P (vector P (fun _ => lo.comp_continuous (continuous_const_smul _)))
  let h (y : X) := if ∃ i, P y i then some (e (j y)).1 else f y
  have new (x : X) (hx : O x) (i) : h (pt e i x) = some (e i).1 := by
    let y := pt e i x
    have py : ∃ i, P y i := ⟨i,by simpa only [P,y,pt,smul_inv_smul] using hx⟩
    have h₁ := (sel y py).1
    have eq : (e (j y)).1 = (e i).1 :=
      u.2.2 _ h₁ x hx.1 _ _ (by unfold pt; rw [inv_smul_smul]; rfl)
    change h y = _
    simp only [h,ite_eq_left py,eq]
  have old : Ext f h := by
    intro y a ha
    have no : ¬ ∃ i, P y i := by
      rintro ⟨i,hi⟩
      have hn := hi.2 i
      rw [pt, inv_smul_smul,ha] at hn
      contradiction
    exact (ite_eq_right no).trans ha
  have full (x) (hx : O x) : Full p h x :=
    ⟨e,fun i => ⟨(u.2.1 x hx.1 i).1,new x hx i,(u.2.1 x hx.1 i).2⟩⟩
  refine ⟨h,⟨⟨?_,?_⟩,?_⟩,old,?_⟩
  · have l := vector P (fun _ => lo.comp_continuous (continuous_const_smul _))
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [l.eventually_eq x,hj.eventually_eq x,hf.1.eventually_eq x] with y a b c
    simp only [h,a,b,c]
  · intro x g he
    unfold h at he
    split at he
    · next a =>
      rw [← Option.some.inj he]
      exact full _ (sel x a)
    obtain ⟨d,hd⟩ := hf.2 x g he
    exact ⟨d,fun i => ⟨(hd i).1,old _ _ (hd i).2.1,(hd i).2.2⟩⟩
  · intro y g u
    unfold h at u
    split at u
    · rw [← Option.some.inj u]
      exact d _
    exact short y g u
  · intro x hx
    by_cases a : O x
    · exact ⟨(e 0).1⁻¹,_,(d 0).inv,new x a 0⟩
    have b : ¬ ∀ i, f (pt e i x) = none := fun s => a ⟨hx,s⟩
    push Not at b
    obtain ⟨i,ne⟩ := b
    obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp ne
    exact ⟨(e i).1⁻¹,g,(d i).inv,old _ _ hg⟩

end Paper9.Cut
