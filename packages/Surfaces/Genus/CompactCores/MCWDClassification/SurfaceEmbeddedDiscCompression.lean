module
public import MCWDClassification.SurfaceEmbeddedDiscInteriorChart
public import MCWDClassification.SurfaceChartCompactCompression
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Metric Topology Function
namespace MCWDClassification

/-- Reparametrize a unit-ball chart by all of ℂ using Mathlib's
unit-ball homeomorphism; its image on the surface is unchanged. -/
theorem exists_full_complex_chart_of_unitBall_chart
    {S : Type*} [TopologicalSpace S]
    (κ : OpenPartialHomeomorph ℂ S) (hκ : κ.source = ball 0 1) :
    ∃ σ : OpenPartialHomeomorph ℂ S, σ.source = univ ∧ σ.target = κ.target := by
  let b : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  let σ := b.trans κ
  refine ⟨σ,?_,?_⟩
  · ext x
    constructor
    · intro _; exact mem_univ _
    · intro _
      refine ⟨mem_univ _,?_⟩
      rw [hκ]
      exact b.map_source (mem_univ _)
  · ext y
    constructor
    · exact fun hy => hy.1
    · intro hy
      refine ⟨hy,?_⟩
      change κ.symm y ∈ b.target
      change κ.symm y ∈ ball (0 : ℂ) 1
      rw [← hκ]
      exact κ.map_target hy

/-- A compact subset of the interior chart of a prescribed embedded
closed disc can be compressed into an open patch of that same interior. -/
theorem exists_supported_compression_in_embedded_disc_interior
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    (e : closedBall (0 : ℂ) 1 → S) (he : Continuous e) (hinj : Injective e)
    {K O : Set S} (hK : IsCompact K)
    (hKt : K ⊆ e '' {v | v.val ∈ ball (0 : ℂ) 1})
    (hO : IsOpen O) (hne : O.Nonempty)
    (hOt : O ⊆ e '' {v | v.val ∈ ball (0 : ℂ) 1}) :
    ∃ H : S ≃ₜ S, H '' K ⊆ O ∧
      ∃ C : Set S, IsCompact C ∧ C ⊆ range e ∧ EqOn H id Cᶜ := by
  obtain ⟨κ,hκ,hκe⟩ :=
    exists_openPartialHomeomorph_ball_of_complex_closedBall_embedding e he hinj
  have ht : κ.target = e '' {v | v.val ∈ ball (0 : ℂ) 1} := by
    ext y
    constructor
    · intro hy
      have hx : κ.symm y ∈ ball (0 : ℂ) 1 := hκ ▸ κ.map_target hy
      refine ⟨⟨κ.symm y,ball_subset_closedBall hx⟩,hx,?_⟩
      rw [← hκe _ hx,κ.right_inv hy]
    · rintro ⟨v,hv,rfl⟩
      rw [← hκe v hv]
      exact κ.map_source (by rwa [hκ])
  obtain ⟨σ,hσ,hσt⟩ := exists_full_complex_chart_of_unitBall_chart κ hκ
  obtain ⟨H,hHK,C,hC,hCt,hHfix⟩ := exists_supported_compression_in_full_complex_chart
    σ hσ hK (by rwa [hσt,ht]) hO hne (by rwa [hσt,ht])
  refine ⟨H,hHK,C,hC,?_,hHfix⟩
  intro x hx
  have hx' := hCt hx
  rw [hσt,ht] at hx'
  exact image_subset_range _ _ hx'

end MCWDClassification
#print axioms MCWDClassification.exists_full_complex_chart_of_unitBall_chart
#print axioms MCWDClassification.exists_supported_compression_in_embedded_disc_interior
