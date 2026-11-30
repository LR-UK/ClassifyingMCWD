module
public import MCWDClassification.Prop52ActualCoordinateUniversalCover
public import MCWDClassification.Prop52ActualMarkedEnclosures

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}

/-- The actual based preimage component of any open plane region is open. -/
theorem preimage_component_open (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) (Ω : Set ℂ) (hΩ : IsOpen Ω) :
    IsOpen (connectedComponentIn
      ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹' Ω) 0) := by
  have hp := (C.projectedCoordinate_mdifferentiableOn N n).continuousOn
  exact (hp.isOpen_inter_preimage (C.planeChart n).open_target hΩ).connectedComponentIn

/-- An actual full-coordinate preimage component projects onto any connected
open subregion of the given plane domain through1. This is derived from the
actual universal disc cover and path lifting. It does not assume a model
coordinate or a kernel limit for the preimage component. -/
theorem preimage_component_image (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hconn : IsConnected Ω)
    (hΩrange : Ω ⊆ range (N.embedding (n + A.cutoff))) (h1 : (1 : ℂ) ∈ Ω) :
    (C.projectedCoordinate N n) '' connectedComponentIn
      ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹' Ω) 0 = Ω := by
  let p := N.planeDiscCover (n + A.cutoff) (P.cover (n + A.cutoff))
  let S : Set (N.planeDomain (n + A.cutoff)) := (Subtype.val : N.planeDomain (n + A.cutoff) → ℂ) ⁻¹' Ω
  have hSo : IsOpen S := hΩ.preimage continuous_subtype_val
  let f : Ω → N.planeDomain (n + A.cutoff) := fun w => ⟨w, hΩrange w.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hrange : range f = S := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hw
      exact ⟨⟨w, hw⟩, Subtype.ext rfl⟩
  let : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp hconn
  have hSc : IsConnected S := by
    rw [← hrange]
    exact isConnected_range hf
  have hp0 : p.projection discZero ∈ S := by
    change N.embedding (n + A.cutoff) ((P.cover (n + A.cutoff)).projection discZero) ∈ Ω
    rw [P.cover_zero, N.base_one]
    exact h1
  let W := connectedComponentIn (p.projection ⁻¹' S) discZero
  have himage := image_lifted_open_region_component p S hSo hSc discZero hp0
  let T := connectedComponentIn ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹' Ω) 0
  have hCcont : Continuous (fun a : unitDisc => C.coordinate n a) := by
    simpa only [Function.comp_def, C.fullCoordinateHomeomorph_coe] using
      (continuous_subtype_val.comp (C.fullCoordinateHomeomorph n).continuous)
  have hcoordW : (fun a : unitDisc => C.coordinate n a) '' W ⊆ T := by
    apply (isPreconnected_connectedComponentIn.image (fun a : unitDisc => C.coordinate n a)
      hCcont.continuousOn).subset_connectedComponentIn
      (show (0 : ℂ) ∈ (fun a : unitDisc => C.coordinate n a) '' W from
        ⟨discZero, mem_connectedComponentIn hp0, by
          have hz : (discZero : ℂ) = 0 := rfl
          change C.coordinate n (discZero : ℂ) = 0
          rw [hz, C.zero]⟩)
    rintro w ⟨a, ha, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [C.planeChart_target]
      exact ⟨a, a.property, rfl⟩
    · change C.projectedCoordinate N n (C.coordinate n a) ∈ Ω
      rw [C.projectedCoordinate_at_disc]
      exact connectedComponentIn_subset (p.projection ⁻¹' S) discZero ha
  apply Subset.antisymm
  · rintro w ⟨ζ, hζ, rfl⟩
    exact (connectedComponentIn_subset _ _ hζ).2
  · intro w hw
    let w' : N.planeDomain (n + A.cutoff) := ⟨w, hΩrange hw⟩
    have hwS : w' ∈ S := hw
    obtain ⟨a, ha, haw⟩ := himage.symm.subset hwS
    refine ⟨C.coordinate n a, hcoordW ⟨a, ha, rfl⟩, ?_⟩
    rw [C.projectedCoordinate_at_disc]
    exact congrArg (fun v : N.planeDomain (n + A.cutoff) => (v : ℂ)) haw

end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

