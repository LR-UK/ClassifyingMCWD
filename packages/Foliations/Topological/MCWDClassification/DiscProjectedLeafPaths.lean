module
public import MCWDClassification.HarmonicProngedFoliations
/-! # Paths in the constructed projected level leaves

Source: source/MCWD.pdf, the covering construction of contracting and
transverse foliations. Connected holomorphic level components upstairs
are path-connected, and their covering projections retain that property.
The canonical leaves are unchanged by this interface conversion.
-/
@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

theorem disc_holomorphic_imaginary_level_isPathConnected
    (h : unitDisc → ℂ) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ c : ℂ, ∀ x, h x = c) (a : unitDisc) :
    IsPathConnected (levelComponent (fun b => (h b).im) a) := by
  apply isPathConnected_surface_levelComponent (fun b => (h b).im)
  intro x
  exact ⟨univ, h, isOpen_univ, mem_univ x, hh.mdifferentiableOn,
    fun y _ => disc_holomorphic_not_eventually_constant h hh hn y,
    fun _ _ => rfl⟩

theorem disc_holomorphic_real_level_isPathConnected
    (h : unitDisc → ℂ) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ c : ℂ, ∀ x, h x = c) (a : unitDisc) :
    IsPathConnected (levelComponent (fun b => (h b).re) a) := by
  let q : unitDisc → ℂ := fun b => Complex.I * h b
  have hqh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q := mdifferentiable_const.mul hh
  have hqn : ¬ ∃ c : ℂ, ∀ x, q x = c := by
    rintro ⟨c, hc⟩
    apply hn
    refine ⟨h a, ?_⟩
    intro x
    have heq : Complex.I * h x = Complex.I * h a := (hc x).trans (hc a).symm
    exact mul_left_cancel₀ Complex.I_ne_zero heq
  have heq : (fun b => (h b).re) = (fun b => (q b).im) := by
    funext b
    simp [q, Complex.mul_im]
  rw [heq]
  exact disc_holomorphic_imaginary_level_isPathConnected q hqh hqn a

theorem projected_real_level_leaves_isPathConnected
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ c : ℂ, ∀ x, h x = c)
    (leaf : M → Set M)
    (hleaf : ∀ a, leaf (p.projection a) =
      p.projection '' levelComponent (fun b => (h b).re) a) :
    ∀ x, IsPathConnected (leaf x) := by
  intro x
  obtain ⟨a, rfl⟩ := p.surjective x
  rw [hleaf a]
  exact (disc_holomorphic_real_level_isPathConnected h hh hn a).image p.holomorphic.continuous

end MCWDClassification
