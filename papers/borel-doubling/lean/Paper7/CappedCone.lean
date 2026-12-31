import Paper7.CappedClosure

/-! # Paper 7, §7.6. Keeping refinement, order units and halves

Use a single finite set of witnesses for three requirements on a
quadruple. Coordinates may repeat. This also covers unary and binary
requirements, without restrictions on the arity of the equations.
-/

open Set Classical
namespace Paper7.Capped
variable {M : Type} [AddCommMonoid M]

structure Cone (M : Type) [AddCommMonoid M] : Prop where
  conical : Conical M
  simple : Simple M
  halves : Halves M
  refines : Refines M

private def Need (a b c d : M) (T : Set M) :=
  (∃ h ∈ T, h+h = a) ∧
  (a ≠ 0 → ∃ z ∈ T, ∃ k : ℕ, 0 < k ∧ b+z = k • a) ∧
  (a+b = c+d → ∃ p ∈ T, ∃ q ∈ T, ∃ r ∈ T, ∃ s ∈ T,
    p+q = a ∧ r+s = b ∧ p+r = c ∧ q+s = d)

private theorem need (H : Cone M) (a b c d : M) :
    ∃ T : Set M, T.Countable ∧ Need a b c d T := by
  obtain ⟨h,hh⟩ := H.halves a
  obtain ⟨z,hz⟩ : ∃ z, a ≠ 0 → ∃ k : ℕ, 0 < k ∧ b+z = k • a := by
    by_cases ha : a = 0
    · exact ⟨0,fun h => (h ha).elim⟩
    obtain ⟨k,pos,z,e⟩ := H.simple a ha b
    exact ⟨z,fun _ => ⟨k,pos,e⟩⟩
  obtain ⟨p,q,r,s,eq⟩ : ∃ p q r s, a+b = c+d →
      p+q = a ∧ r+s = b ∧ p+r = c ∧ q+s = d := by
    by_cases e : a+b = c+d
    · obtain ⟨p,q,r,s,h⟩ := H.refines a b c d e
      exact ⟨p,q,r,s,fun _ => h⟩
    · exact ⟨0,0,0,0,fun h => (e h).elim⟩
  refine ⟨{h,z,p,q,r,s},by simp,⟨h,by simp,hh⟩,fun ha => ⟨z,by simp,hz ha⟩,?_⟩
  exact fun e => ⟨p,by simp,q,by simp,r,by simp,s,by simp,eq e⟩

theorem Cone.countable (H : Cone M) (seed : Set M) (hs : seed.Countable) :
    ∃ S : AddSubmonoid M, Countable S ∧ seed ⊆ S ∧ Cone S := by
  choose F hf hw using need H
  obtain ⟨S,small,sub,closed⟩ := countable_envelope F seed hs hf
  refine ⟨S,small,sub,?_,?_,?_,?_⟩
  · intro x y e
    obtain ⟨h,k⟩ := H.conical _ _ (show x.val + y.val = 0 from congrArg Subtype.val e)
    exact ⟨Subtype.ext h,Subtype.ext k⟩
  · intro a ha b
    obtain ⟨z,hz,k,pos,e⟩ := (hw a b a b).2.1 (fun h => ha (Subtype.ext h))
    refine ⟨k,pos,⟨z,closed _ a.property _ b.property _ a.property _ b.property hz⟩,?_⟩
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_nsmul]
    exact e
  · intro a
    obtain ⟨h,hh,e⟩ := (hw a a a a).1
    exact ⟨⟨h,closed _ a.property _ a.property _ a.property _ a.property hh⟩,Subtype.ext e⟩
  · intro a b c d e
    obtain ⟨p,hp,q,hq,r,hr,s,hs',h₁,h₂,h₃,h₄⟩ :=
      (hw a b c d).2.2 (congrArg Subtype.val e)
    have inc := closed _ a.property _ b.property _ c.property _ d.property
    exact ⟨⟨p,inc hp⟩,⟨q,inc hq⟩,⟨r,inc hr⟩,⟨s,inc hs'⟩,
      Subtype.ext h₁,Subtype.ext h₂,Subtype.ext h₃,Subtype.ext h₄⟩

end Paper7.Capped