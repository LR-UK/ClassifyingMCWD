module
public import MCWDClassification.NonproperSphereCluster
public import MCWDClassification.MeromorphicBoundaryClusters
public import MCWDClassification.MeromorphicProperConnectivity

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped Topology OnePoint Manifold
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Nonproperness of the ACTUAL Fatou restriction gives a target-interior
cluster value at infinity. All finite source boundary points are excluded
by the proved spherical boundary condition. No essential-infinity or
cluster-value hypothesis is assumed. -/
theorem nonproper_forwardComponent_infinity_cluster
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hnp : ¬ IsProperMap (f.forwardComponentMap hn hz n)) :
    (∞ : OnePoint ℂ) ∈ frontier
      (((↑) : ℂ → OnePoint ℂ) '' (f.forwardComponent z n : Set ℂ)) ∧
      ∃ y ∈ (f.forwardComponent z (n + 1) : Set ℂ),
        (y : OnePoint ℂ) ∈ TauCeti.clusterSetOn
          (fun q : OnePoint ℂ => q.elim (∞ : OnePoint ℂ)
            (FunctionTheory.meromorphicSphereValue f.representative))
          (((↑) : ℂ → OnePoint ℂ) '' (f.forwardComponent z n : Set ℂ)) ∞ := by
  let U := f.forwardComponent z n
  let V := f.forwardComponent z (n + 1)
  let H := fun q : OnePoint ℂ => q.elim (∞ : OnePoint ℂ)
    (FunctionTheory.meromorphicSphereValue f.representative)
  have hm : MapsTo f.representative U V := fun x hx =>
    (f.forwardComponentMap hn hz n ⟨x, hx⟩).property
  have hc : Continuous (fun x : U => f.representative x) :=
    continuous_subtype_val.comp (f.forwardComponentMap_holomorphic hn hz n).continuous
  have hH : ∀ x ∈ (U : Set ℂ), H (x : OnePoint ℂ) = (f.representative x : OnePoint ℂ) := by
    intro x hx
    exact FunctionTheory.meromorphicSphereValue_of_analytic
      (f.fatouSet_subset_validOrbitSet
        (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hx) 0)
  obtain ⟨a, ha, y, hy, hcluster⟩ := MCWDClassification.exists_spherical_boundary_cluster_of_not_proper
    U V f.representative hm hc H hH hnp
  have haInf : a = (∞ : OnePoint ℂ) := by
    by_contra hne
    obtain ⟨b, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hne
    have hyF := f.forwardComponent_spherical_clusterSet_subset_frontier hn hz n ha hcluster
    have hyI : (y : OnePoint ℂ) ∈ interior (((↑) : ℂ → OnePoint ℂ) '' (V : Set ℂ)) := by
      rw [(OnePoint.isOpen_image_coe.mpr V.isOpen).interior_eq]
      exact ⟨y, hy, rfl⟩
    exact hyF.2 hyI
  subst a
  exact ⟨ha, y, hy, hcluster⟩

/-- A bounded actual Fatou component has a proper one-step restriction.
This follows from the nonproper infinity cluster witness and compactness
of its actual planar closure; no extension at infinity is assumed. -/
theorem forwardComponentMap_isProper_of_isBounded
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hB : Bornology.IsBounded (f.forwardComponent z n : Set ℂ)) :
    IsProperMap (f.forwardComponentMap hn hz n) := by
  by_contra hnp
  obtain ⟨hInf, _⟩ := f.nonproper_forwardComponent_infinity_cluster hn hz n hnp
  have hK : IsCompact (closure (f.forwardComponent z n : Set ℂ)) := hB.isCompact_closure
  have hclosed : IsClosed (((↑) : ℂ → OnePoint ℂ) '' closure (f.forwardComponent z n : Set ℂ)) :=
    (hK.image OnePoint.continuous_coe).isClosed
  have hcl : closure (((↑) : ℂ → OnePoint ℂ) '' (f.forwardComponent z n : Set ℂ)) ⊆
      ((↑) : ℂ → OnePoint ℂ) '' closure (f.forwardComponent z n : Set ℂ) :=
    closure_minimal (image_mono subset_closure) hclosed
  exact OnePoint.infty_notMem_image_coe (hcl (frontier_subset_closure hInf))

end WanderingDynamics.PlaneMeromorphicMap
