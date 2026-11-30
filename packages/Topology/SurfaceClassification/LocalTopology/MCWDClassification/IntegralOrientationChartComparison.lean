module
/- The comparison proof adapts LocalOrientation.lean:62–196 from
qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
It is stated for two given charts and their differentiable transition,
so no smooth manifold structure on the ambient capped surface is assumed.
The relative-homology naturality argument is retained from that proof. -/
public import MCWDClassification.CanonicalOrientation.Topology.Homology.LocalDerivativeComparison

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set CategoryTheory ContinuousMap DifferentialGeometry.Topology
open scoped Topology

namespace MCWDClassification
universe u

/-- Two chart identifications of local homology differ by the determinant
sign of their actual transition map. -/
theorem integral_chart_maps_eq_transition_det_sign
    {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T1Space X]
    (e f : OpenPartialHomeomorph X E) (p : X)
    (hx : p ∈ e.source) (hy : p ∈ f.source)
    (he : DifferentiableAt ℝ (e.symm.trans f) (e p))
    (he' : DifferentiableAt ℝ (e.symm.trans f).symm ((e.symm.trans f) (e p))) :
    (SignType.sign (LinearMap.det
      (fderiv ℝ (f ∘ e.symm) (e p)).toLinearMap) : ℤ) •
      (integralRelativeHomologyMap (Module.finrank ℝ E)
        (toContinuousMap (Homeomorph.subRight (e p)))
        (show MapsTo (Homeomorph.subRight (e p))
          ({e p}ᶜ : Set E) ({0}ᶜ : Set E) from fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
          e p hx).hom.hom =
      (integralRelativeHomologyMap (Module.finrank ℝ E)
        (toContinuousMap (Homeomorph.subRight (f p)))
        (show MapsTo (Homeomorph.subRight (f p))
          ({f p}ᶜ : Set E) ({0}ᶜ : Set E) from fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
          f p hy).hom.hom := by
  let n := Module.finrank ℝ E
  let g := e.symm.trans f
  let c : ℤ := SignType.sign (LinearMap.det (fderiv ℝ g (e p)).toLinearMap)
  have hga : e p ∈ g.source := by
    change e p ∈ e.target ∧ e.symm (e p) ∈ f.source
    exact ⟨e.map_source hx, by rwa [e.left_inv hx]⟩
  have hgp : g (e p) = f p := by
    change f (e.symm (e p)) = f p
    rw [e.left_inv hx]
  have hsign := integralLocalHomologyOpenPartialHomeomorphIso_translation_eq_det_sign
    g (e p) hga he he'
  let U := e.source ∩ f.source
  have hU : IsOpen U := e.open_source.inter f.open_source
  have hpU : p ∈ U := ⟨hx, hy⟩
  have hUe : U ⊆ e.source := fun _ hz => hz.1
  have hUf : U ⊆ f.source := fun _ hz => hz.2
  let J := integralLocalHomologyNeighborhoodIso n p U hU hpU
  let Jg := integralLocalHomologyNeighborhoodIso n (e p) g.source g.open_source hga
  let Ie := integralLocalHomologyOpenPartialHomeomorphIso n e p hx
  let If := integralLocalHomologyOpenPartialHomeomorphIso n f p hy
  let Ig := integralLocalHomologyOpenPartialHomeomorphIso n g (e p) hga
  have hUeg : MapsTo e U g.source := by
    intro z hz
    change e z ∈ e.target ∧ e.symm (e z) ∈ f.source
    refine ⟨e.map_source hz.1, ?_⟩
    rw [e.left_inv hz.1]
    exact hz.2
  let q : C(U, g.source) :=
    ⟨fun z => ⟨e z, hUeg z.property⟩,
      ((e.continuousOn.mono hUe).domRestrict).subtype_mk _⟩
  have hq : MapsTo q ({(⟨p, hpU⟩ : U)}ᶜ : Set U)
      ({(⟨e p, hga⟩ : g.source)}ᶜ : Set g.source) := by
    intro z hz heq
    apply hz
    apply Subtype.ext
    apply e.injOn z.property.1 hx
    exact congrArg (fun w : g.source => (w : E)) heq
  let F : C(U, E) := ⟨fun z => f z, (f.continuousOn.mono hUf).domRestrict⟩
  have hF : MapsTo F ({(⟨p, hpU⟩ : U)}ᶜ : Set U) ({f p}ᶜ : Set E) :=
    fun z hz heq => hz (Subtype.ext (f.injOn z.property.2 hy heq))
  let G : C(g.source, E) := ⟨fun z => g z, g.continuousOn.domRestrict⟩
  have hG : MapsTo G ({(⟨e p, hga⟩ : g.source)}ᶜ : Set g.source)
      ({g (e p)}ᶜ : Set E) :=
    fun z hz heq => hz (Subtype.ext (g.injOn z.property hga heq))
  let Te := toContinuousMap (Homeomorph.subRight (e p))
  let Tf := toContinuousMap (Homeomorph.subRight (f p))
  let Tg := toContinuousMap (Homeomorph.subRight (g (e p)))
  have hTe : MapsTo Te ({e p}ᶜ : Set E) ({0}ᶜ : Set E) := fun _ hz => sub_ne_zero.mpr hz
  have hTf : MapsTo Tf ({f p}ᶜ : Set E) ({0}ᶜ : Set E) := fun _ hz => sub_ne_zero.mpr hz
  have hTg : MapsTo Tg ({g (e p)}ᶜ : Set E) ({0}ᶜ : Set E) := fun _ hz => sub_ne_zero.mpr hz
  change (integralRelativeHomologyMap n Tg hTg).comp Ig.hom.hom =
    c • integralRelativeHomologyMap n Te hTe at hsign
  have heJ : Ie.hom.hom.comp J.hom.hom =
      Jg.hom.hom.comp (integralRelativeHomologyMap n q hq) := by
    rw [integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n e p U hU hpU hUe]
    change integralRelativeHomologyMap n _ _ =
      (integralRelativeHomologyMap n _ _).comp (integralRelativeHomologyMap n _ _)
    rw [← integralRelativeHomologyMap_comp]
    rfl
  have hfJ : If.hom.hom.comp J.hom.hom = integralRelativeHomologyMap n F hF :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n f p U hU hpU hUf
  have hgJ : Ig.hom.hom.comp Jg.hom.hom = integralRelativeHomologyMap n G hG :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
      n g (e p) g.source g.open_source hga Subset.rfl
  have hmiddle : Ig.hom.hom.comp (Jg.hom.hom.comp (integralRelativeHomologyMap n q hq)) =
      (integralRelativeHomologyMap n G hG).comp (integralRelativeHomologyMap n q hq) := by
    rw [← LinearMap.comp_assoc, hgJ]
  have hmaps : Tg.comp (G.comp q) = Tf.comp F := by
    ext z
    change f (e.symm (e z)) - f (e.symm (e p)) = f z - f p
    rw [e.left_inv z.property.1, e.left_inv hx]
  let L := c • (integralRelativeHomologyMap n Te hTe).comp Ie.hom.hom
  let R := (integralRelativeHomologyMap n Tf hTf).comp If.hom.hom
  have hcomp : L.comp J.hom.hom = R.comp J.hom.hom := by
    calc
      L.comp J.hom.hom = (c • integralRelativeHomologyMap n Te hTe).comp
          (Ie.hom.hom.comp J.hom.hom) := by
        simp only [L, LinearMap.smul_comp, LinearMap.comp_assoc]
      _ = ((integralRelativeHomologyMap n Tg hTg).comp Ig.hom.hom).comp
          (Ie.hom.hom.comp J.hom.hom) := by rw [hsign]
      _ = (integralRelativeHomologyMap n Tg hTg).comp
          (Ig.hom.hom.comp (Jg.hom.hom.comp (integralRelativeHomologyMap n q hq))) := by
        rw [heJ, LinearMap.comp_assoc]
      _ = (integralRelativeHomologyMap n Tg hTg).comp
          ((integralRelativeHomologyMap n G hG).comp (integralRelativeHomologyMap n q hq)) := by
        rw [hmiddle]
      _ = (integralRelativeHomologyMap n Tf hTf).comp (integralRelativeHomologyMap n F hF) := by
        rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp,
          ← integralRelativeHomologyMap_comp]
        simp only [hmaps]
      _ = (integralRelativeHomologyMap n Tf hTf).comp (If.hom.hom.comp J.hom.hom) := by rw [hfJ]
      _ = R.comp J.hom.hom := (LinearMap.comp_assoc _ _ _).symm
  change L = R
  apply LinearMap.ext
  intro z
  have hz : J.hom.hom (J.inv.hom z) = z := congrArg (fun k => k.hom z) J.inv_hom_id
  have h := LinearMap.congr_fun hcomp (J.inv.hom z)
  change L (J.hom.hom (J.inv.hom z)) = R (J.hom.hom (J.inv.hom z)) at h
  rw [hz] at h
  exact h

end MCWDClassification
#print axioms MCWDClassification.integral_chart_maps_eq_transition_det_sign
