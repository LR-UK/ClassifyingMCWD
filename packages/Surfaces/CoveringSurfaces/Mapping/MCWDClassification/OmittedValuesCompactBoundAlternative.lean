module
public import MCWDClassification.TwoOmittedValuesSphereSelection
public import MCWDClassification.Prop52DiscLimitLocalBoundedness
public import MCWDClassification.Prop52SphericalConstantChartAdapters
@[expose] public section
noncomputable section
open Set Filter Metric Function OnePoint
open scoped Topology
namespace MCWDClassification
open NoWanderingDomains FunctionTheory

/-- Published Great Picard proof's actual compact-bound alternative:
for holomorphic maps omitting zero and one on a connected open domain,
one subsequence is bounded on ANY prescribed compact set, either directly
or after taking reciprocals. The spherical limit alternatives and bounds
are DERIVED from the checked Montel/Hurwitz and finite-chart APIs. -/
theorem exists_subsequence_compact_norm_bound_or_inverse
    {U K : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (f : ℕ → ℂ → ℂ) (hf : ∀ n,DifferentiableOn ℂ (f n) U)
    (hzero : ∀ n z,z ∈ U → f n z ≠ 0) (hone : ∀ n z,z ∈ U → f n z ≠ 1) :
    ∃ φ : ℕ → ℕ,StrictMono φ ∧
      ((∃ M : ℝ,∀ n z,z ∈ K → ‖f (φ n) z‖ ≤ M) ∨
       (∃ M : ℝ,∀ n z,z ∈ K → ‖(f (φ n) z)⁻¹‖ ≤ M)) := by
  classical
  obtain ⟨φ,g,hφ,hconv,hAlt⟩ := exists_spherical_subsequence_two_omitted_values
    hU hUc f hf (by norm_num : (0 : ℂ) ≠ 1) hzero hone
  refine ⟨φ,hφ,?_⟩
  rcases hAlt with hfinite | hinfty
  · let q : ℂ → ℂ := fun z => if hz : z ∈ U then chartFiniteMap (g ⟨z,hz⟩) else 0
    have hqz (z : U) : q z = chartFiniteMap (g z) := by simp only [q,dite_eq_left z.2]
    have hc0 := prop52_finiteChart_locallyUniform_on_open hU
      (F := fun n z => ((f (φ n) z : ℂ) : ℂ̂)) g hconv hfinite
    have hc : TendstoLocallyUniformlyOn (fun n => f (φ n)) q atTop U := by
      rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
      exact hc0.congr_right (fun z => (hqz z).symm)
    have hfc : ∀ n,ContinuousOn (f (φ n)) K := fun n => (hf (φ n)).continuousOn.mono hKU
    have hqc : ContinuousOn q K :=
      (hc.continuousOn (.of_forall fun n => (hf (φ n)).continuousOn)).mono hKU
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hc.mono hKU)
    exact Or.inl (prop52_uniform_limit_compact_norm_bound hK (fun n => f (φ n)) q hfc hqc hu)
  · have hcSphere : TendstoLocallyUniformlyOn
        (fun n z => ((f (φ n) z : ℂ) : ℂ̂)) (fun _ => (∞ : ℂ̂)) atTop U := by
      rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
      exact hconv.congr_right hinfty
    have hc := prop52_infinite_constant_spherical_limit_reciprocal hU (fun n => f (φ n)) hcSphere
    have hfc : ∀ n,ContinuousOn (fun z => (f (φ n) z)⁻¹) K :=
      fun n => (((hf (φ n)).inv (hzero (φ n))).continuousOn).mono hKU
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hc.mono hKU)
    exact Or.inr (prop52_uniform_limit_compact_norm_bound hK
      (fun n z => (f (φ n) z)⁻¹) (fun _ => 0) hfc continuousOn_const hu)

end MCWDClassification
