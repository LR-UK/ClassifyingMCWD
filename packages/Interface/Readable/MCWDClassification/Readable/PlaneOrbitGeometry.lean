module
public import DefinitionSections.SurfaceConformalModels
public import MCWDClassification.Readable.PlaneCoverGeometry
public import MCWDClassification.Readable.PlaneAnnulusTopology
public import MCWDClassification.Readable.FatouCompatibility
public import MCWDClassification.IntrinsicAnnulusModulus
public import MCWDClassification.ReadableAnnulusModelConversion
@[expose] public section
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal BigOperators
namespace MCWDClassificationPalomar.Implementation
open AreaDeficit.Surfaces

theorem forwardDomain_opens_eq (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) (n : ℕ) :
    let g := MCWDClassificationLegacy.meromorphicMap f hf
    let H : g.IsWanderingDomain U := (isWanderingDomain_iff f hf U).mp hU
    Implementation.forwardDomainOpens f U n = g.forwardComponent (g.wanderingBasePoint H) n :=
  Opens.ext (forwardDomain_eq_canonical f hf hU n)

theorem orbitDistance_eq (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) (n : ℕ) (z w : U) :
    orbitDistance f U n z w = MCWDClassificationLegacy.orbitDistance f U n z w := by
  let g := MCWDClassificationLegacy.meromorphicMap f hf
  have H : g.IsWanderingDomain U := (isWanderingDomain_iff f hf U).mp hU
  let z₀ := g.wanderingBasePoint H
  let F := g.wanderingSystem H H.nonconstant z₀.property
  let x : g.forwardComponent z₀ n := F.orbit (g.wanderingInitialPoint H z₀ z) n
  let y : g.forwardComponent z₀ n := F.orbit (g.wanderingInitialPoint H z₀ w) n
  change _ = MCWDClassification.Plain.orbitDistance f U n z w
  rw [MCWDClassification.Plain.orbitDistance_eq f hf H n]
  change hyperbolicDistance (Implementation.forwardDomainOpens f U n) ((f^[n]) z) ((f^[n]) w) =
    MCWDClassification.coverDistance (F.discCover n) x y
  rw [forwardDomain_opens_eq f hf hU n]
  have hx : (x : ℂ) = (f^[n]) z := g.wanderingInitialPoint_orbit_coe H z₀ z n
  have hy : (y : ℂ) = (f^[n]) w := g.wanderingInitialPoint_orbit_coe H z₀ w n
  rw [←hx,←hy]
  exact hyperbolicDistance_eq (F.discCover n) x y

theorem initialDistance_eq (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) (z w : U) :
    hyperbolicDistance U z w = MCWDClassificationLegacy.orbitDistance f U 0 z w := by
  rw [←orbitDistance_eq f hf hU 0 z w]
  rfl

theorem chartDerivative_eq {U V : Opens ℂ} (f : ℂ → ℂ)
    (g : U → V) (hg : ∀ x, (g x : ℂ) = f x) (x : U) :
    deriv ((chartAt ℂ (g x)) ∘ g ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) =
      deriv f x := by
  have hc := U.chartAt_subtype_val_symm_eventuallyEq (H := ℂ) (x := x)
  have he : (chartAt ℂ (g x)) ∘ g ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (x : ℂ)] f := by
    filter_upwards [hc] with z hz
    change (g ((chartAt ℂ x).symm z) : ℂ) = f z
    rw [hg]
    congr 1
    exact hz.symm
  exact he.deriv_eq

theorem scalarDistortion_eq {U V : Opens ℂ} (p : DiscCover U) (q : DiscCover V)
    (f : ℂ → ℂ) (g : U → V) (hg : ∀ x, (g x : ℂ) = f x) (x : U) :
    hyperbolicDensity V (f x) * ‖deriv f x‖ / hyperbolicDensity U x =
      MCWDClassification.hyperbolicDistortion p q g x := by
  rw [←hg x,hyperbolicDensity_eq q (g x),hyperbolicDensity_eq p x]
  unfold MCWDClassification.hyperbolicDistortion
  rw [chartDerivative_eq f g hg x]

theorem orbitLambda_eq (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) (n : ℕ) (z : U) :
    orbitLambda f U n z = MCWDClassificationLegacy.orbitLambda f U n z := by
  let g := MCWDClassificationLegacy.meromorphicMap f hf
  have H : g.IsWanderingDomain U := (isWanderingDomain_iff f hf U).mp hU
  let z₀ := g.wanderingBasePoint H
  let F := g.wanderingSystem H H.nonconstant z₀.property
  let x : g.forwardComponent z₀ n := F.orbit (g.wanderingInitialPoint H z₀ z) n
  change _ = MCWDClassification.Plain.orbitDistortion f U n z
  rw [MCWDClassification.Plain.orbitDistortion_eq f hf H n]
  unfold orbitLambda
  rw [Function.iterate_succ_apply' f n (z : ℂ)]
  change hyperbolicDensity (Implementation.forwardDomainOpens f U (n+1)) (f ((f^[n]) z)) *
    ‖deriv f ((f^[n]) z)‖ / hyperbolicDensity (Implementation.forwardDomainOpens f U n) ((f^[n]) z) =
    MCWDClassification.hyperbolicDistortion (F.discCover n) (F.discCover (n+1)) (F.map n) x
  rw [forwardDomain_opens_eq f hf hU n,forwardDomain_opens_eq f hf hU (n+1)]
  have hx : (x : ℂ) = (f^[n]) z := g.wanderingInitialPoint_orbit_coe H z₀ z n
  rw [←hx]
  exact scalarDistortion_eq (F.discCover n) (F.discCover (n+1)) f (F.map n) (fun _ => rfl) x

theorem planePathLength_eq {U : Opens ℂ} (p : DiscCover U) {x y : U} (γ : Path x y) :
    planePathLength γ = MCWDClassification.hyperbolicPathLength p γ := by
  let := MCWDClassification.coverMetricSpace p
  unfold planePathLength MCWDClassification.hyperbolicPathLength eVariationOn
  simp only [edist_dist,MCWDClassification.coverMetricSpace_dist]
  change (⨆ q : ℕ × {a : ℕ → unitInterval // Monotone a},
    ∑ i ∈ Finset.range q.1, ENNReal.ofReal
      (hyperbolicDistance U (γ (q.2.val (i+1))) (γ (q.2.val i)))) =
    (⨆ q : ℕ × {a : ℕ → unitInterval // Monotone a ∧ ∀ i, a i ∈ (univ : Set unitInterval)},
    ∑ i ∈ Finset.range q.1, ENNReal.ofReal
      (MCWDClassification.coverDistance p (γ (q.2.val (i+1))) (γ (q.2.val i))))
  simp_rw [hyperbolicDistance_eq p]
  apply le_antisymm
  · apply iSup_le
    intro q
    exact le_iSup_of_le ⟨q.1,⟨q.2.val,q.2.property,fun _ => trivial⟩⟩ le_rfl
  · apply iSup_le
    intro q
    exact le_iSup_of_le ⟨q.1,⟨q.2.val,q.2.property.1⟩⟩ le_rfl

theorem planeInjectivityRadius_eq {U : Opens ℂ} (p : DiscCover U) (z : U) :
    planeInjectivityRadius U z = MCWDClassification.injectivityRadius p z := by
  have values : {r : ℝ≥0∞ | ∃ x : U, (x : ℂ) = (z : ℂ) ∧ ∃ γ : Path x x,
      ¬ γ.Homotopic (Path.refl x) ∧ r = planePathLength γ / 2} =
      range (fun γ : {γ : Path z z // ¬ γ.Homotopic (Path.refl z)} =>
        MCWDClassification.hyperbolicPathLength p γ.val / 2) := by
    ext r
    constructor
    · rintro ⟨x,hx,γ,hγ,rfl⟩
      have he : x = z := Subtype.ext hx
      subst x
      exact ⟨⟨γ,hγ⟩,by rw [planePathLength_eq p]⟩
    · rintro ⟨γ,rfl⟩
      exact ⟨z,rfl,γ.val,γ.property,by rw [planePathLength_eq p]⟩
  unfold planeInjectivityRadius
  change sInf {r : ℝ≥0∞ | ∃ x : U, (x : ℂ) = (z : ℂ) ∧ ∃ γ : Path x x,
    ¬ γ.Homotopic (Path.refl x) ∧ r = planePathLength γ / 2} = _
  rw [values,sInf_range]
  rfl

theorem orbitRadius_eq (f : ℂ → ℂ) (hf : IsMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) (n : ℕ) (z : U) :
    orbitRadius f U n z = MCWDClassificationLegacy.orbitRadius f U n z := by
  let g := MCWDClassificationLegacy.meromorphicMap f hf
  have H : g.IsWanderingDomain U := (isWanderingDomain_iff f hf U).mp hU
  let z₀ := g.wanderingBasePoint H
  let F := g.wanderingSystem H H.nonconstant z₀.property
  let x : g.forwardComponent z₀ n := F.orbit (g.wanderingInitialPoint H z₀ z) n
  change _ = MCWDClassification.Plain.orbitRadius f U n z
  rw [MCWDClassification.Plain.orbitRadius_eq f hf H n]
  change planeInjectivityRadius (Implementation.forwardDomainOpens f U n) ((f^[n]) z) =
    MCWDClassification.injectivityRadius (F.discCover n) x
  rw [forwardDomain_opens_eq f hf hU n]
  have hx : (x : ℂ) = (f^[n]) z := g.wanderingInitialPoint_orbit_coe H z₀ z n
  rw [←hx]
  exact planeInjectivityRadius_eq (F.discCover n) x

/-- The bounded round-annulus models used by the implementation are also included
in the standard public modulus. -/
theorem conformalAnnulusModulus_le_annulusModulus {M : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] :
    MCWDClassification.conformalAnnulusModulus M ≤ surfaceAnnulusModulus M := by
  exact MCWDClassificationPalomar.conformalAnnulusModulus_le_annulusModulus

/-- The fixed punctured-plane definition agrees with the implementation's
variable-radius topological annulus models. -/
theorem isDoublyConnected_iff {M : Type*} [TopologicalSpace M] :
    IsDoublyConnected M ↔ MCWDClassification.IsDoublyConnected M := by
  constructor
  · rintro ⟨e⟩
    exact ⟨0,le_rfl,zero_lt_one,
      ⟨e.trans (roundAnnulusHomeomorphPuncturedPlane 0 le_rfl zero_lt_one).symm⟩⟩
  · rintro ⟨r,hr0,hr1,⟨e⟩⟩
    exact ⟨e.trans (roundAnnulusHomeomorphPuncturedPlane r hr0 hr1)⟩

end MCWDClassificationPalomar.Implementation
