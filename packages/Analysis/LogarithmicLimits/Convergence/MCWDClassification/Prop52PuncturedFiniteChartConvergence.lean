module
public import MCWDClassification.Prop52NormalFamilySelection

/-! Finite-chart convergence on the punctured plane, obtained from the
existing verified local finite-chart convergence estimate. -/
@[expose] public section
open Set Filter Metric Function Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains FunctionTheory

/-- Spherical convergence to an everywhere finite limit on the punctured
plane is actual complex locally uniform convergence of finite readings. -/
theorem finiteChart_locallyUniform_on_punctured_plane
    {F : ℕ → ℂ → ℂ̂} (g : C(({0}ᶜ : Set ℂ), ℂ̂))
    (hconv : TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) => F n z) g atTop)
    (hfinite : ∀ z, g z ≠ ∞) :
    TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) => chartFiniteMap (F n z))
      (fun z => chartFiniteMap (g z)) atTop := by
  classical
  let G : ℂ → ℂ̂ := fun z => if hz : z ≠ 0 then g ⟨z, hz⟩ else ((0 : ℂ) : ℂ̂)
  have hGz (z : ({0}ᶜ : Set ℂ)) : G z = g z := by
    dsimp only [G]
    split_ifs with hz
    · rfl
    · exact (hz z.2).elim
  have hGeq : G ∘ (Subtype.val : ({0}ᶜ : Set ℂ) → ℂ) = g := funext hGz
  have hGc : ContinuousOn G ({0}ᶜ : Set ℂ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (G ∘ (Subtype.val : ({0}ᶜ : Set ℂ) → ℂ))
    rw [hGeq]
    exact g.continuous
  have hFG : TendstoLocallyUniformlyOn F G atTop ({0}ᶜ : Set ℂ) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, hGeq]
    exact hconv
  intro V hV z
  obtain ⟨r, hr, _, _, _, hu⟩ := exists_finite_chart_convergence
    isClosed_singleton.isOpen_compl hGc hFG z.2
    (by rw [hGz]; exact hfinite z)
  refine ⟨Subtype.val ⁻¹' closedBall (z : ℂ) r,
    continuous_subtype_val.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hr), ?_⟩
  filter_upwards [hu V hV] with n hn
  intro w hw
  simpa only [hGz] using hn (w : ℂ) hw

end MCWDClassification

