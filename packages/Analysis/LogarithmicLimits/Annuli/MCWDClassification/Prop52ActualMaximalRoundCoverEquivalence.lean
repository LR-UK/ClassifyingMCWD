module
public import MCWDClassification.Prop52AmbientCoverEquivalence
public import MCWDClassification.Prop52ActualFullProjectionLog
public import MCWDClassification.Prop52ActualRoundExponentialCover

/-! The author's actual based maximal-round component and negative
exponential preimage are biholomorphic, by CONSTRUCTED inverse covering
maps. The full-coordinate component's simple connectedness is proved. -/
@[expose] public section
open Set Function Filter Metric Topology AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}

/-- The SAME actual based maximal-round preimage is equivalent to the
convex negative-exponential preimage, fixing0 and commuting with both
actual projections. No equivalence or simple connectedness of T is assumed. -/
theorem exists_actual_maximal_round_cover_equivalence
    (C : Prop52FullCoordinateData A) (N : Prop52NormalizedPlaneData F z u D)
    (n : ℕ) (t : ℝ) (ht : 0 < t)
    (h1 : (1 : ℂ) ∈ prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff))) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      e.source = C.maximalRoundPreimage N n ∧
      e.target = (fun ζ : ℂ => translationExp t (-ζ)) ⁻¹'
        prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff)) ∧
      DifferentiableOn ℂ e (C.planeChart n).target ∧
      DifferentiableOn ℂ e e.source ∧ DifferentiableOn ℂ e.symm e.target ∧ e 0 = 0 ∧
      (∀ ζ ∈ (C.planeChart n).target, translationExp t (-e ζ) = C.projectedCoordinate N n ζ) ∧
      (∀ ζ ∈ e.target, C.projectedCoordinate N n (e.symm ζ) = translationExp t (-ζ)) ∧
      SimplyConnectedSpace (C.maximalRoundPreimage N n) := by
  let Q : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ,isClosed_singleton.isOpen_compl⟩
  let U := C.fullCoordinateDomain n
  let V := N.planeDomain (n+A.cutoff)
  let W : TopologicalSpace.Opens ℂ := ⟨prop52MaximalRoundRegion V,
    prop52_maximalRoundRegion_open V V.isOpen⟩
  let T : TopologicalSpace.Opens ℂ := ⟨C.maximalRoundPreimage N n,C.maximalRoundPreimage_open N n⟩
  let p : U → V := C.fullCoordinateProjection N n
  let r : ℂ → ℂ := C.projectedCoordinate N n
  have hpr (x : U) : (p x : ℂ) = r x := C.fullCoordinateProjection_coe N n x
  have hp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p := by
    apply (mdifferentiable_subtypeVal_comp_iff V p).mp
    have heq : (Subtype.val ∘ p) = fun x : U => r x := funext hpr
    rw [heq]
    intro x
    exact ((C.projectedCoordinate_mdifferentiableOn N n x x.2).mdifferentiableAt
      (U.isOpen.mem_nhds x.2)).comp x (mdifferentiable_subtype_val U x)
  have hpc : IsCoveringMap p := (C.fullCoordinateProjection_universal N n).1
  let E : ℂ → Q := fun ζ => ⟨translationExp t (-ζ),translationExp_ne_zero t (-ζ)⟩
  have hE : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E := by
    apply (mdifferentiable_subtypeVal_comp_iff Q E).mp
    exact ((differentiable_translationExp t).comp differentiable_id.neg).mdifferentiable
  let k : ℂ := -((2*Real.pi/t : ℝ) : ℂ)*Complex.I
  have hk : k ≠ 0 := mul_ne_zero (neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (div_ne_zero Real.two_pi_pos.ne' ht.ne'))) Complex.I_ne_zero
  have hEeq : E = (fun w : ℂ => (⟨Complex.exp w,Complex.exp_ne_zero w⟩ : Q)) ∘
      Homeomorph.mulLeft₀ k hk := by
    funext ζ
    apply Subtype.ext
    change translationExp t (-ζ) = Complex.exp (k*ζ)
    rw [prop52_negative_exponential_eq]
    congr 1
    dsimp [k]
    ring
  have hEc : IsCoveringMap E := by
    rw [hEeq]
    exact Complex.isCoveringMap_exp.comp_homeomorph (Homeomorph.mulLeft₀ k hk)
  let B : TopologicalSpace.Opens ℂ := ⟨(fun ζ : ℂ => translationExp t (-ζ)) ⁻¹' (W : Set ℂ),
    W.isOpen.preimage (continuous_subtype_val.comp hE.continuous)⟩
  have h0V : (0 : ℂ) ∉ (V : Set ℂ) := N.zero_not_mem_range (n+A.cutoff)
  have h1env : (1 : ℂ) ∈ prop52RoundEnvelope (V : Set ℂ) :=
    connectedComponentIn_subset (prop52RoundEnvelope V) 1 h1
  let : SimplyConnectedSpace B :=
    (prop52_round_exponential_projection_universal V V.isOpen h0V h1env t ht).2.2
  obtain ⟨φ,hφ,hφ0,hfac⟩ := C.exists_actual_full_negative_exponential_lift N n t ht
  have hU0 : (0 : ℂ) ∈ U := by
    change (0 : ℂ) ∈ (C.planeChart n).target
    simpa only [Complex.ofReal_zero] using C.real_axis_mem_domain n 0
  have hr0 : r 0 = 1 := C.projectedCoordinate_zero N n
  have hE0 : (E 0 : ℂ) = 1 := by simp [E,translationExp]
  have hWV : (W : Set ℂ) ⊆ V := prop52_maximalRoundRegion_subset V
  obtain ⟨e,_,_,he,_,hsc⟩ := exists_based_cover_component_homeomorph Q U V W T B
    p hp hpc E hE hEc r φ hpr hU0 hr0 hE0 h1 hWV rfl rfl hφ hφ0 hfac
  have hφT : DifferentiableOn ℂ φ (T : Set ℂ) := hφ.mono (by
    intro x hx
    exact (connectedComponentIn_subset _ _ hx).1)
  obtain ⟨q,hqs,hqt,hqd,hqi,hqf⟩ := exists_ambient_biholomorph_of_open_homeomorph T B e φ hφT he
  refine ⟨q,hqs,hqt,?_,hqd,hqi,?_,?_,?_,hsc⟩
  · rw [hqf]
    exact hφ
  · rw [hqf]
    exact hφ0
  · intro ζ hζ
    rw [hqf]
    exact hfac ζ hζ
  · intro ζ hζ
    have hζT : q.symm ζ ∈ C.maximalRoundPreimage N n := by
      change q.symm ζ ∈ (T : Set ℂ)
      rw [← hqs]
      exact q.map_target hζ
    have hζU : q.symm ζ ∈ (C.planeChart n).target := (connectedComponentIn_subset _ _ hζT).1
    have hback : φ (q.symm ζ) = ζ := by rw [← hqf]; exact q.right_inv hζ
    exact (hfac _ hζU).symm.trans (congrArg (fun w => translationExp t (-w)) hback)

end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData




