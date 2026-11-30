module
public import MCWDClassification.Prop52MaximalRoundImageKernel

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D)
include C hc u hu D hD

/-- Compact exhaustion by the SAME actual maximal centred round regions
of the manuscript's physical plane domains. -/
theorem eventually_compact_subset_actual_maximal_round_regions
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ({0}ᶜ : Set ℂ)) :
    ∀ᶠ n in atTop, K ⊆ prop52MaximalRoundRegion (N.planeDomain n) :=
  prop52_compact_kernel_maximal_round_regions (fun n => (N.planeDomain n : Set ℂ))
    (C.eventually_compact_subset_actual_plane_domains hc u hu D hD N) K hK hKU

/-- The actual source minimum r_n tends to0, with no choice of a substitute
annulus radius. Positivity still belongs to the separate orientation step. -/
theorem actual_exact_inner_radius_tendsto_zero :
    Tendsto (fun n => prop52InnerRadius (N.planeDomain n)) atTop (𝓝 0) :=
  prop52_exact_inner_radius_tendsto_zero_of_compact_kernel
    (fun n => (N.planeDomain n : Set ℂ))
    (C.eventually_compact_subset_actual_plane_domains hc u hu D hD N)

/-- Eventual nondegeneracy and exact identification of the lower boundary
of the actual maximal round region. The full unit circle hypothesis from
the preliminary set-theoretic lemma is now a proved conclusion. -/
theorem eventually_actual_maximal_round_inner_boundary :
    ∀ᶠ n in atTop, (1 : ℂ) ∈ prop52MaximalRoundRegion (N.planeDomain n) ∧
      prop52InnerRadius (N.planeDomain n) < 1 ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 →
        (w ∈ prop52MaximalRoundRegion (N.planeDomain n) ↔
          prop52InnerRadius (N.planeDomain n) < ‖w‖) := by
  filter_upwards [C.eventually_unit_circle_subset_actual_plane_domains hc u hu D hD N]
    with n hn
  have h1 : (1 : ℂ) ∈ prop52RoundEnvelope (N.planeDomain n) :=
    (prop52_one_mem_roundEnvelope_iff _).mpr hn
  have h0 : (0 : ℂ) ∉ (N.planeDomain n : Set ℂ) := N.zero_not_mem_range n
  have h1C : (1 : ℂ) ∈ prop52MaximalRoundRegion (N.planeDomain n) := mem_connectedComponentIn h1
  refine ⟨h1C, ?_, ?_⟩
  · simpa only [norm_one] using prop52_inner_radius_lt_norm_in_maximal
      (N.planeDomain n) (N.planeDomain n).isOpen h0 h1 h1C
  · exact fun w hw => prop52_maximal_round_inner_boundary_exact
      (N.planeDomain n) (N.planeDomain n).isOpen h0 h1 w hw
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

