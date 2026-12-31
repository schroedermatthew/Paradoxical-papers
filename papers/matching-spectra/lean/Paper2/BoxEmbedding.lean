import Paper2.ConeSchedule
import Paper2.RootExtension
import Paper2.SquareExtension
import Paper2.SimplePart

/-!
The instance of Wehrung's embedding theorem needed for §10.1. Solve
one equation at a time and then restrict to the component of the peak.
Only ordinary divisibility of the final simple cone is needed here.
-/
namespace Paper2
namespace Ambient

theorem canStep : CanStep := by
  intro C a r
  rcases r with ⟨i,j,k,l⟩ | ⟨i,k⟩
  · by_cases he : a i + a j = a k + a l
    · obtain ⟨N,mon,ct,hc,f,hf,w,x,y,z,hw,hx,hy,hz⟩ :=
        extend_square C.conical _ _ _ _ he
      exact ⟨{ M := N, add := mon, small := ct, conical := hc },f,hf,fun _ => ⟨w,x,y,z,hw,hx,hy,hz⟩⟩
    · exact ⟨C,AddMonoidHom.id _,fun _ _ h => h,fun e => (he e).elim⟩
  · by_cases hk : 0 < k
    · obtain ⟨N,mon,ct,hc,f,hf,u,hu,h⟩ := extend_root C.conical (a i) k hk
      refine ⟨{ M := N, add := mon, small := ct, conical := hc },f,hf,fun _ j l he => ⟨u,hu,h _ _ ?_⟩⟩
      apply hf
      rw [map_add,map_add]
      exact he
    · exact ⟨C,AddMonoidHom.id _,fun _ _ h => h,fun e => (hk e).elim⟩

end Ambient

/-- §10.1. Embed the box in the countable simple part of the limit cone. -/
theorem cone_embedding {t d : ℕ} [NeZero d] (ht : 2 ≤ t) : ConeEmbedding t d := by
  have : NeZero t := ⟨by omega⟩
  let C : Ambient.Cone := { M := BoxCone t d, conical := BoxCone.conical }
  obtain ⟨M,mon,ct,hc,hsq,hr,f,hf⟩ := Ambient.countable_ambient Ambient.canStep C
  exact simple_part ht hc hsq hr f hf

/-- Theorem 6, including the number of colors. -/
theorem theorem6 {t d : ℕ} (ht : 2 ≤ t) (hd : max (t+2) (2*t-1) ≤ d) :
    ∃ F : Forest d (d-t + d*t*(t+1)), F.Threshold t := by
  have : NeZero d := ⟨by omega⟩
  exact theorem6_of_embedding ht hd (cone_embedding ht)

/-- The two choices for the properly infinite side in §10.6. -/
theorem theorem6_asymmetric {d : ℕ} (hd : 5 ≤ d) (left : Bool) :
    ∃ F : Forest d (d-2 + d*2*(2+1)), F.Threshold 2 ∧
      (F.G.ProperlyInfinite F.G.left ↔ left = true) ∧
      (F.G.ProperlyInfinite F.G.leftᶜ ↔ left = false) := by
  have : NeZero d := ⟨by omega⟩
  exact theorem6_asymmetric_of_embedding hd (cone_embedding le_rfl) left

end Paper2
