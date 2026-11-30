module
public import MCWDClassification.FiniteCircleCovering
public import MCWDClassification.ProperRegularSystemCovering

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Transport the circle-covering classification to subsets of ambient
spaces. This lets the regular target leaf be used with its actual subtype
topology, rather than replacing the surface by a model circle. -/
theorem isJordanCurve_of_proper_covering
    {M N : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace N]
    {A : Set M} {B : Set N} (hA : IsConnected A)
    (p : A → B) (hc : IsCoveringMap p) (hp : IsProperMap p)
    (hB : TauCeti.IsJordanCurve B) : TauCeti.IsJordanCurve A := by
  let : Nonempty A := hA.nonempty.to_subtype
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hA.isPreconnected
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hB
  have hj := jordan_univ_of_proper_circle_covering (e ∘ p)
    (hc.homeomorph_comp e) (e.isProperMap.comp hp)
  have h := hj.image continuous_subtype_val.continuousOn Subtype.val_injective.injOn
  simpa only [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq] using h

/--Source: source/MCWD.pdf.                
                                                                      
                                                                        
                                                            -/
theorem HyperbolicSystem.regular_leaf_isJordanCurve_of_iterated_leaf
    (F : HyperbolicSystem) (hF : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) (hp : ∀ n, IsProperMap (F.map n))
    (u : ∀ n, C(F.U n, ℝ))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hh : ∀ n x, RiemannDynamics.MHarmonicAt (u n) x)
    (hu : ∀ k x y, u k x = u k y ↔
      Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0))
    (n k : ℕ) (a : F.U n)
    (hr : ∀ x ∈ levelComponent (u n) a,
      fderiv ℝ ((u n) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0)
    (ht : TauCeti.IsJordanCurve (levelComponent (u (n + k)) (F.iterate n k a))) :
    TauCeti.IsJordanCurve (levelComponent (u n) a) := by
  obtain ⟨hc, hproper, _, _⟩ := F.regular_leaf_finite_covering hF hthin hp u hrec hh hu n k a hr
  exact isJordanCurve_of_proper_covering (isConnected_levelComponent (u n) a)
    _ hc hproper ht

end MCWDClassification
