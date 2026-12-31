import Paper9.EtaleCover
import Paper9.CoverDeck

/-! §3.2. Packings by actual arrows of an étale groupoid with
finitely many sheets. Row and target sheet are locally constant.
The arrow itself varies continuously on the source. -/
open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut.Etale
variable {X D I : Type} [TopologicalSpace X] [TopologicalSpace D]
    {E : Etale X D} {A B : Set (X × I)} {m n : ℕ}

def embed (C : Set (X × I)) :=
  {y : Units X I | y.1.2 = false ∧ (y.1.1,y.2) ∈ C}

def incl (x : X × I) : Units X I := ((x.1,false),x.2)
def forget (y : Units X I) : X × I := (y.1.1,y.2)

omit [TopologicalSpace X] in
lemma incl_inj : Function.Injective (incl : X × I → _) :=
  fun _ _ e => congrArg forget e

omit [TopologicalSpace X] in
lemma incl_mem {x : X × I} (a : x ∈ A) : incl x ∈ embed A := ⟨rfl,a⟩

omit [TopologicalSpace X] in
lemma of_embed {y : Units X I} (h : y ∈ embed A) :
    ∃ x : A, incl x.val = y := by
  refine ⟨⟨forget y,h.2⟩,?_⟩
  exact Prod.ext (Prod.ext rfl h.1.symm) rfl

variable [TopologicalSpace I] [DiscreteTopology I]

omit [DiscreteTopology I] in
lemma incl_continuous : Continuous (incl : X × I → _) :=
  (continuous_fst.prodMk continuous_const).prodMk continuous_snd

omit [DiscreteTopology I] in
lemma forget_continuous : Continuous (forget : Units X I → _) :=
  (continuous_fst.comp continuous_fst).prodMk continuous_snd

omit [DiscreteTopology I] in
lemma embed_clopen (a : IsClopen A) : IsClopen (embed A) :=
  ((isClopen_discrete {false}).preimage (continuous_snd.comp continuous_fst)).inter
    (a.preimage forget_continuous)

structure ArrowPacking (E : Etale X D) (A B : Set (X × I)) (m n : ℕ) where
  arrow : Fin m → A → D
  sheet : Fin m → A → I
  row : Fin m → A → Fin n
  cont : ∀ i, Continuous (arrow i)
  lc_sheet : ∀ i, IsLocallyConstant (sheet i)
  lc_row : ∀ i, IsLocallyConstant (row i)
  src : ∀ i x, E.src (arrow i x) = x.val.1
  into : ∀ i x, (E.dst (arrow i x),sheet i x) ∈ B
  inj : ∀ i j x y, row i x = row j y → sheet i x = sheet j y →
    E.dst (arrow i x) = E.dst (arrow j y) → i = j ∧ x = y

def ArrowFits (E : Etale X D) (A B : Set (X × I)) (m n : ℕ) :=
  Nonempty (E.ArrowPacking A B m n)

def ArrowComparison (E : Etale X D) (I : Type) [TopologicalSpace I] :=
  ∀ A B : Set (X × I), IsClopen A → IsClopen B → ∀ n, 0 < n →
    E.ArrowFits A B (n+1) n → E.ArrowFits A B 1 1

end Paper9.Cut.Etale
