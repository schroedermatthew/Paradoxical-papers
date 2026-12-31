import Paper2.LayoutOld
import Paper2.LayoutLoads
import Paper2.LayoutLaw

/-! §8. The named matchings have the prescribed spectra before the final
union of clopen pieces of the same color. -/
noncomputable section
open Classical
namespace Paper2.Layout
open CompletionColors
variable {d t m : ℕ} (hd : 2 ≤ d) (hm : 0 < m) (n : Fin (d-1) → ℕ) (g : Fin t → ℕ)
local notation "V" => Space hd hm n g
local notation "R" => site hd hm n g

theorem spectra (hd' : 3 ≤ d) [T2Space (Space hd hm n g)] [BorelSpace (Space hd hm n g)]
    {H : Graph V (Name d g)} (J : Joined (baseGraph hd hm n g) R H)
    (T : Table H hd') (hr : ∀ x, ∃ b, T.region x = (R x).region.tag b)
    (ha : ∀ x i, x ∈ H.active i → Agreement (T.role i) (T.region x)
      (T.region (H.turn i x)) (R x).z (R (H.turn i x)).z)
    {M S : AddSubmonoid ℕ}
    (hM : AddSubmonoid.closure (insert d (Set.range g)) = M)
    (hS : AddSubmonoid.closure (insert d (Set.range n)) = S)
    (ht : ∀ k, StarTable d m k (Sum.elim n g) → k ∈ S) :
    H.clopenSpectrum = M ∧ H.EdgeLists S := by
  obtain ⟨D,μ,p,hE,hp,hi,hb⟩ := J.exception
  obtain ⟨c,x,hl⟩ := charge_law hd' hE hp (site_lc hd hm n g) hi hb
  obtain ⟨v,hv,hlv,hvsum⟩ := old_vectors hd hm n g hd' J T hr
  obtain ⟨valid,lc,total⟩ := T.vector_load g (fun x => (R x).z) v
    ((site_lc hd hm n g).comp Site.z) (fun x => (R x).z_le) ha hv hlv hvsum
  refine ⟨(clopenSpectrum_of_marks hd' T.regular hl valid lc total).trans hM,
    Graph.edge_lists T.regular hS ?_ (old_bound hd hm n g J S ht)⟩
  intro A hA j
  obtain ⟨w,hw,hlw,hfull,hbound,hoff⟩ := old_arrows hd hm n g hd' J T hr j
  let a := T.both_arrows (n j) w hw hlw hfull hbound hoff
  rcases hA with rfl | rfl
  · exact a.1.offers
  · exact a.2.offers

end Paper2.Layout
