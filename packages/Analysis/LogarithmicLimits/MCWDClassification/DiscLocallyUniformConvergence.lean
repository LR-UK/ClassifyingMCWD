module
public import MCWDClassification.PreferredLiftNormality
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Locally uniform convergence into a subtype is detected by its inclusion. -/
theorem locallyUniform_subtype_iff {X Y I : Type*} [TopologicalSpace X]
    [UniformSpace Y] {s : Set Y} (f : I → X → s) (g : X → s) (p : Filter I) :
    TendstoLocallyUniformly f g p ↔
      TendstoLocallyUniformly (fun i x => (f i x : Y)) (fun x => (g x : Y)) p := by
  simp only [tendstoLocallyUniformly_iff_forall_tendsto, uniformity_subtype,
    tendsto_comap_iff, Function.comp_def]

/-- The plane-extension representation used for analytic estimates has
exactly the locally uniform convergence required for maps of the disc. -/
theorem locallyUniform_disc_iff_planeExtension (f : ℕ → unitDisc → unitDisc)
    (g : unitDisc → unitDisc) :
    TendstoLocallyUniformly f g atTop ↔
      TendstoLocallyUniformlyOn
        (fun n => planeExtension (fun u => (f n u : ℂ)))
        (planeExtension (fun u => (g u : ℂ))) atTop (ball (0 : ℂ) 1) := by
  rw [locallyUniform_subtype_iff,
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  change TendstoLocallyUniformly (fun i x => (f i x : ℂ)) (fun x => (g x : ℂ)) atTop ↔
    TendstoLocallyUniformly
      (fun n (x : unitDisc) => planeExtension (fun u => (f n u : ℂ)) x)
      (fun x : unitDisc => planeExtension (fun u => (g u : ℂ)) x) atTop
  simp only [planeExtension_coe]

end MCWDClassification

