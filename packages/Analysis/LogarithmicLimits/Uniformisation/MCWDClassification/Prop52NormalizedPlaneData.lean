module
public import MCWDClassification.Prop52ActualSystemSetup
public import MCWDClassification.ThinSystemRegularSaturations
public import TauCeti.Topology.FilledHull

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A planar set separates a point from infinity when the point lies in a
bounded complementary component. This uses the existing Tau Ceti filled hull,
with the separating set removed, and does not prescribe an orientation. -/
def prop52BoundedSide (C : Set ℂ) : Set ℂ := TauCeti.filledHull C \ C

/-- The planar normalization in the paragraph preceding Proposition5.2
(source lines1226–1240). The domains are represented by conformal open
embeddings because infinity is excluded. The last two fields state precisely
the source's separation assumptions (c) and (d). The harmonic family and the
contracting foliation remain explicit parameters, tied to the actual system
by the later construction. No coordinate, annulus, orientation or convergence
conclusion of Proposition5.2 is included as a field. -/
structure Prop52NormalizedPlaneData
    (F : HyperbolicSystem) (z : F.U 0)
    (u : ∀ n, C(F.U n, ℝ))
    (D : ∀ n, SingularAnalyticFoliation (F.U n)) where
  embedding : ∀ n, F.U n → ℂ
  holomorphic : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (embedding n)
  open_embedding : ∀ n, Topology.IsOpenEmbedding (embedding n)
  base_one : ∀ n, embedding n (F.orbit z n) = 1
  avoids_zero : ∀ n x, embedding n x ≠ 0
  base_separation : ∀ᶠ n in atTop,
    (0 : ℂ) ∈ prop52BoundedSide (embedding n '' (D n).leaf (F.orbit z n))
  height_order : ∀ x y : F.U 0, u 0 y < u 0 x → ∀ᶠ n in atTop,
    embedding n '' (D n).leaf (F.orbit y n) ⊆
      prop52BoundedSide (embedding n '' (D n).leaf (F.orbit x n))

/-- Candidate inner radii for the actual centred round annulus in source
line1242. The outer radius is exactly1, not a comparable radius. -/
def prop52AdmissibleInnerRadii (Ω : Set ℂ) : Set ℝ :=
  {r | r ∈ Icc 0 1 ∧ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ⊆ Ω}

/-- The actual minimal inner radius used in Proposition5.2. -/
def prop52InnerRadius (Ω : Set ℂ) : ℝ := sInf (prop52AdmissibleInnerRadii Ω)

theorem prop52_admissible_inner_radii_nonempty (Ω : Set ℂ) :
    (prop52AdmissibleInnerRadii Ω).Nonempty := by
  refine ⟨1, ⟨⟨zero_le_one, le_rfl⟩, ?_⟩⟩
  intro w hw
  exact False.elim ((not_lt_of_ge hw.1.le) hw.2)

theorem prop52_admissible_inner_radii_bddBelow (Ω : Set ℂ) :
    BddBelow (prop52AdmissibleInnerRadii Ω) := ⟨0, fun _ hr => hr.1.1⟩

/-- The infimum is itself admissible. Each point strictly outside the
infimum already lies outside some admissible radius. Thus the minimality
assertion does not require a separate attainment hypothesis. -/
theorem prop52_inner_radius_is_minimum (Ω : Set ℂ) :
    prop52InnerRadius Ω ∈ prop52AdmissibleInnerRadii Ω ∧
      ∀ r ∈ prop52AdmissibleInnerRadii Ω, prop52InnerRadius Ω ≤ r := by
  have hne := prop52_admissible_inner_radii_nonempty Ω
  have hb := prop52_admissible_inner_radii_bddBelow Ω
  have hzero : 0 ≤ prop52InnerRadius Ω :=
    le_csInf hne (fun r hr => hr.1.1)
  have hone : prop52InnerRadius Ω ≤ 1 :=
    csInf_le hb (show 1 ∈ prop52AdmissibleInnerRadii Ω from
      ⟨⟨zero_le_one, le_rfl⟩, fun _ hw => False.elim ((not_lt_of_ge hw.1.le) hw.2)⟩)
  refine ⟨⟨⟨hzero, hone⟩, ?_⟩, fun r hr => csInf_le hb hr⟩
  intro w hw
  obtain ⟨r, hr, hrw⟩ := exists_lt_of_csInf_lt hne hw.1
  exact hr.2 ⟨hrw, hw.2⟩

namespace Prop52NormalizedPlaneData

variable {F : HyperbolicSystem} {z : F.U 0}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (N : Prop52NormalizedPlaneData F z u D)

/-- The actual range is open and contains the normalized orbit point1. -/
theorem range_open_and_one_mem (n : ℕ) :
    IsOpen (range (N.embedding n)) ∧ (1 : ℂ) ∈ range (N.embedding n) :=
  ⟨(N.open_embedding n).isOpen_range, ⟨F.orbit z n, N.base_one n⟩⟩

/-- The normalized planar domains omit0 exactly as in source assumption(b). -/
theorem zero_not_mem_range (n : ℕ) : (0 : ℂ) ∉ range (N.embedding n) := by
  rintro ⟨x, hx⟩
  exact N.avoids_zero n x hx

/-- For each actual normalized domain, the prescribed minimal radius exists
and is the radius defined above, including times before nondegeneracy is proved. -/
theorem actual_inner_radius_minimum (n : ℕ) :
    prop52InnerRadius (range (N.embedding n)) ∈ Icc 0 1 ∧
      {w : ℂ | prop52InnerRadius (range (N.embedding n)) < ‖w‖ ∧ ‖w‖ < 1}
        ⊆ range (N.embedding n) ∧
      ∀ r ∈ Icc (0 : ℝ) 1,
        {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ⊆ range (N.embedding n) →
          prop52InnerRadius (range (N.embedding n)) ≤ r := by
  obtain ⟨hm, hmin⟩ := prop52_inner_radius_is_minimum (range (N.embedding n))
  exact ⟨hm.1, hm.2, fun r hr hsub => hmin r ⟨hr, hsub⟩⟩

end Prop52NormalizedPlaneData
end MCWDClassification
