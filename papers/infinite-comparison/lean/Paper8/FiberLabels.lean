import Paper8.FiberBlock

/-! §8.5. For each distinct projected destination choose one lift.
The correction between this lift and the original move belongs to
the stabilizer and can therefore be carried out in the model. -/

open Set
namespace Paper8.Fiber
variable {G X Y P : Type} [Group G] [MulAction G X] [MulAction G Y]
    [MetricSpace X] [MetricSpace P] [ContinuousConstSMul G X] {y : Y}
    [MulAction (MulAction.stabilizer G y) P]
    {ρ : X → Y} {D : Finset G} {t : ℕ → G} {V : Set X} {k : ℕ}

theorem one_block (e : P → X) (hc : Continuous e) (hi : Function.Injective e)
    (he : ∀ (h : MulAction.stabilizer G y) p, e (h • p) = h.val • e p)
    (hP : ∀ p, ρ (e p) = y) (eqv : ∀ (g : G) x, ρ (g • x) = g • ρ x)
    (hv : IsOpen V) (hd : ReturnCover D V) (ht : Apart D y t)
    (lmw : LMWClopen (MulAction.stabilizer G y))
    (ha : TopologicallyAmenable (MulAction.stabilizer G y) P)
    (color : D ↪ Fin (2^k)) (slot : Fin (3^k) ↪ ℕ)
    (M : Model (MulAction.stabilizer G y) P) :
    Block G e ρ {x | M.single x} V
      (range fun a : Fin (3^k) × D => a.2.val • t (slot a.1) • y) := by
  classical
  let H := MulAction.stabilizer G y
  let target (a : Fin (3^k) × D) := a.2.val • t (slot a.1) • y
  let L := range target
  let : Fintype L := (finite_range target).fintype
  let label (i : Fin (3^k)) (d : D) : L := ⟨target (i,d),mem_range_self _⟩
  choose rep hrep using (fun z : L => z.property)
  let r (z : L) := (rep z).2.val * t (slot (rep z).1)
  have hr (z : L) : r z • y = z.val := by
    unfold r
    rw [mul_smul]
    exact hrep z
  have fix (i : Fin (3^k)) (d : D) : (r (label i d))⁻¹ * (d.val * t (slot i)) ∈ H := by
    rw [show H = MulAction.stabilizer G y from rfl,MulAction.mem_stabilizer_iff,
      mul_smul,inv_smul_eq_iff,hr,mul_smul]
  let g (i : Fin (3^k)) (d : D) : H := ⟨_,fix i d⟩
  let B (j : L) := (fun z => r j • e (M.proj z)) ⁻¹' V
  have op (j) : IsOpen (B j) :=
    hv.preimage ((continuous_const_smul _).comp (hc.comp M.continuous))
  have cover (i : Fin (3^k)) (x : M.space) : ∃ d, g i d • x ∈ B (label i d) := by
    obtain ⟨a,hm,hit⟩ := hd (t (slot i) • e (M.proj x))
    let d : D := ⟨a,hm⟩
    refine ⟨d,?_⟩
    change r (label i d) • e (M.proj (g i d • x)) ∈ V
    rw [M.equiv,he]
    change r (label i d) • ((r (label i d))⁻¹ * (a * t (slot i))) • e (M.proj x) ∈ V
    rw [mul_smul (r (label i d))⁻¹,smul_inv_smul,mul_smul]
    exact hit
  have sep (i j : Fin (3^k)) (d a : D) (eq : label i d = label j a) : i = j :=
    slot.injective (ht _ _ _ d.property _ a.property (congrArg Subtype.val eq))
  have pack := pack_block B op color label g cover sep
  exact descend_pack M e hi H.subtype he r Subtype.val (fun j => j.property)
    Subtype.val_injective (fun j p => by rw [eqv,hP,hr])
    (Pack.reduce_open lmw (M.amenable ha) k pack)

end Paper8.Fiber
