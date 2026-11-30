module
public import MCWDClassification.Systems
public import BoundedWanderingDomains.Surfaces.LocalCoveringDiscs

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/--Source: source/MCWD.pdf.                      
                                                                       
                                                     -/
theorem exists_pointed_lift_step (F : HyperbolicSystem) (z : F.U 0) (n : ℕ)
    (p : DiscCover (F.U n)) (hp : p.projection discZero = F.orbit z n) :
    ∃ (q : DiscCover (F.U (n + 1))) (g : unitDisc → unitDisc),
      q.projection discZero = F.orbit z (n + 1) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ g discZero = discZero ∧
      F.map n ∘ p.projection = q.projection ∘ g ∧
      ¬ ∃ c : unitDisc, ∀ u, g u = c := by
  obtain ⟨q, hq⟩ := (F.discCover (n + 1)).exists_centred (F.orbit z (n + 1))
  let : LocallyPathConnectedSpace unitDisc := ChartedSpace.locallyPathConnectedSpace ℂ unitDisc
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  have hbase : q.projection discZero = F.map n (p.projection discZero) := by
    rw [hq, hp]
    rfl
  obtain ⟨g, hg0, hfac, hg⟩ := exists_holomorphic_lift q.holomorphic q.covering
    ((F.holomorphic n).comp p.holomorphic) discZero discZero hbase
  refine ⟨q, g, hq, hg, hg0, hfac.symm, ?_⟩
  rintro ⟨c, hc⟩
  apply F.nonconstant n
  refine ⟨q.projection c, ?_⟩
  intro x
  obtain ⟨u, rfl⟩ := p.surjective x
  have he := congrFun hfac u
  simpa only [Function.comp_apply, hc u] using he.symm

/-- The initial covering in the recursive proof of Lemma 2.6. -/
theorem exists_initial_pointed_cover (F : HyperbolicSystem) (z : F.U 0) :
    ∃ p : DiscCover (F.U 0), p.projection discZero = z :=
  (F.discCover 0).exists_centred z

end MCWDClassification
