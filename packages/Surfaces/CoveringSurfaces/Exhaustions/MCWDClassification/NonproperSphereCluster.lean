module
public import MCWDClassification.NonproperBoundaryCluster
public import Mathlib.Analysis.Complex.Basic
public import MCWDClassification.OnePointClusterTransport

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace MCWDClassification

/-- Express the actual nonproper boundary-cluster witness on the sphere.
Source and target are transported by Mathlib's homeomorphisms onto their
finite sphere images; properness is preserved by that SAME conjugacy. -/
theorem exists_spherical_boundary_cluster_of_not_proper
    (A B : TopologicalSpace.Opens ℂ) (f : ℂ → ℂ) (hm : MapsTo f A B)
    (hc : Continuous (fun x : A => f x))
    (H : OnePoint ℂ → OnePoint ℂ)
    (hH : ∀ x ∈ (A : Set ℂ), H (x : OnePoint ℂ) = (f x : OnePoint ℂ))
    (hnp : ¬ IsProperMap (hm.restrict f A B)) :
    ∃ a ∈ frontier (((↑) : ℂ → OnePoint ℂ) '' (A : Set ℂ)),
      ∃ y ∈ (B : Set ℂ), (y : OnePoint ℂ) ∈ TauCeti.clusterSetOn H
        (((↑) : ℂ → OnePoint ℂ) '' (A : Set ℂ)) a := by
  let As : TopologicalSpace.Opens (OnePoint ℂ) :=
    ⟨((↑) : ℂ → OnePoint ℂ) '' (A : Set ℂ), OnePoint.isOpen_image_coe.mpr A.isOpen⟩
  let Bs : TopologicalSpace.Opens (OnePoint ℂ) :=
    ⟨((↑) : ℂ → OnePoint ℂ) '' (B : Set ℂ), OnePoint.isOpen_image_coe.mpr B.isOpen⟩
  let eA := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (A : Set ℂ)
  let eB := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (B : Set ℂ)
  let g : A → B := hm.restrict f A B
  have hg : Continuous g := hc.subtype_mk _
  have hmS : MapsTo H As Bs := by
    rintro x ⟨y, hy, rfl⟩
    change H (y : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' (B : Set ℂ)
    rw [hH y hy]
    exact ⟨f y, hm hy, rfl⟩
  let gS : As → Bs := hmS.restrict H As Bs
  have hcomm : gS ∘ eA = eB ∘ g := by
    funext x
    apply Subtype.ext
    exact hH x x.property
  have heq : gS = eB ∘ g ∘ eA.symm := by
    funext x
    obtain ⟨y, rfl⟩ := eA.surjective x
    simpa only [Function.comp_apply, eA.symm_apply_apply] using congrFun hcomm y
  have hgS : Continuous gS := by
    rw [heq]
    exact eB.continuous.comp (hg.comp eA.symm.continuous)
  have hnpS : ¬ IsProperMap gS := by
    intro hp
    have hcomp : IsProperMap (eB ∘ g) := hcomm ▸ hp.comp eA.isProperMap
    exact hnp (isProperMap_of_comp_of_inj hg eB.continuous hcomp eB.injective)
  obtain ⟨a, ha, y, hy, hcluster⟩ := exists_boundary_cluster_of_not_proper As Bs H hmS
    (continuous_subtype_val.comp hgS) hnpS
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨a, ha, v, hv, hcluster⟩

end MCWDClassification
