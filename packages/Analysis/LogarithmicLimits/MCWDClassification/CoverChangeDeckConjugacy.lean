module
public import MCWDClassification.PreferredLiftComparison

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Covering changes conjugate deck transformations in both directions. -/
theorem mem_discDeckGroup_conj_iff
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p q : DiscCover M) (e : DiscAut)
    (he : q.projection ∘ e.val = p.projection) (γ : DiscAut) :
    (MulAut.conj e) γ ∈ discDeckGroup q ↔ γ ∈ discDeckGroup p := by
  have hp (x : unitDisc) : q.projection (e.val x) = p.projection x := congrFun he x
  constructor
  · intro h x
    have hx := h (e.val x)
    change q.projection (e.val (γ.val (e.val.symm (e.val x)))) = q.projection (e.val x) at hx
    simpa only [e.val.symm_apply_apply, hp] using hx
  · intro h x
    change q.projection (e.val (γ.val (e.val.symm x))) = q.projection x
    rw [hp, h, ← hp]
    rw [e.val.apply_symm_apply]

/-- Exact equality of deck groups under the covering-change conjugacy. -/
theorem discDeckGroup_map_conj_cover_change
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p q : DiscCover M) (e : DiscAut)
    (he : q.projection ∘ e.val = p.projection) :
    (discDeckGroup p).map (MulAut.conj e).toMonoidHom = discDeckGroup q := by
  ext δ
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact (mem_discDeckGroup_conj_iff p q e he γ).mpr hγ
  · intro hδ
    refine ⟨(MulAut.conj e⁻¹) δ, ?_, ?_⟩
    · apply (mem_discDeckGroup_conj_iff p q e he _).mp
      simpa [MulAut.conj_apply, mul_assoc] using hδ
    · simp [MulAut.conj_apply, mul_assoc]

end MCWDClassification
