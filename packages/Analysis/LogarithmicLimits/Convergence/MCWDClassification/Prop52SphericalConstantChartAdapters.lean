module
public import MCWDClassification.Prop52OpenDomainFiniteChart
public import MCWDClassification.Prop52OpenDomainSphericalHurwitz

@[expose] public section
open Set Filter Metric Function Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains FunctionTheory

/-- A finite constant spherical limit is the same complex local uniform
limit. This applies on any open complex domain. -/
theorem prop52_finite_constant_spherical_limit_chart
    {U : Set ℂ} (hU : IsOpen U) (f : ℕ → ℂ → ℂ) (b : ℂ)
    (hc : TendstoLocallyUniformlyOn (fun n z => ((f n z : ℂ) : ℂ̂))
      (fun _ => (b : ℂ̂)) atTop U) :
    TendstoLocallyUniformlyOn f (fun _ => b) atTop U := by
  let g : C(U, ℂ̂) := ⟨fun _ => (b : ℂ̂),continuous_const⟩
  have htyped : TendstoLocallyUniformly (fun n (z : U) => ((f n z : ℂ) : ℂ̂)) g atTop :=
    (tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe).mp hc
  have hh := prop52_finiteChart_locallyUniform_on_open hU (F := fun n z => ((f n z : ℂ) : ℂ̂)) g htyped
    (fun _ => OnePoint.coe_ne_infty b)
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  exact hh

/-- An infinite constant spherical limit makes the actual complex
reciprocals converge locally uniformly to zero. Values at zero are harmless
finite-chart extensions and are removed by univalence in the anchor estimate. -/
theorem prop52_infinite_constant_spherical_limit_reciprocal
    {U : Set ℂ} (hU : IsOpen U) (f : ℕ → ℂ → ℂ)
    (hc : TendstoLocallyUniformlyOn (fun n z => ((f n z : ℂ) : ℂ̂))
      (fun _ => (∞ : ℂ̂)) atTop U) :
    TendstoLocallyUniformlyOn (fun n z => (f n z)⁻¹) (fun _ => (0 : ℂ)) atTop U := by
  let g : C(U, ℂ̂) := ⟨fun _ => ((0 : ℂ) : ℂ̂),continuous_const⟩
  have hinv := tendstoLocallyUniformlyOn_sphere_inversion hc
  have htyped : TendstoLocallyUniformly
      (fun n (z : U) => inversionGL • ((f n z : ℂ) : ℂ̂)) g atTop := by
    change TendstoLocallyUniformly
      (fun n (z : U) => inversionGL • ((f n z : ℂ) : ℂ̂))
      (fun _ => ((0 : ℂ) : ℂ̂)) atTop
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe] at hinv
    simpa only [inversionGL_smul_infty,Function.comp_def] using hinv
  have hh := prop52_finiteChart_locallyUniform_on_open hU (F := fun n z => inversionGL • ((f n z : ℂ) : ℂ̂)) g htyped
    (fun _ => OnePoint.coe_ne_infty 0)
  have hread (z : ℂ) : chartFiniteMap (inversionGL • (z : ℂ̂)) = z⁻¹ := by
    rw [inversionGL_smul_coe]
    split_ifs with hz
    · subst z; simp [chartFiniteMap]
    · rfl
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  have hfun : (fun n (z : U) => chartFiniteMap (inversionGL • ((f n z : ℂ) : ℂ̂))) =
      (fun n (z : U) => (f n z)⁻¹) := funext fun n => funext fun z => hread (f n z)
  rw [hfun] at hh
  exact hh
end MCWDClassification




