module
public import MCWDClassification.AnnulusBoundaryLimits

@[expose] public section
open Set Filter Topology
noncomputable section
namespace MCWDClassification

/-- Convergence to a radial end consists of radial convergence and
 eventual membership in the coordinate domain. -/
theorem tendsto_annulusRadialApproach_iff {α : Type*}
    (e : OpenPartialHomeomorph ℂ ℂ) (q : ℝ) (F : Filter α) (f : α → ℂ) :
    Tendsto f F (annulusRadialApproach e q) ↔
      Tendsto (fun x => ‖f x‖) F (𝓝 q) ∧ ∀ᶠ x in F, f x ∈ e.source := by
  simp only [annulusRadialApproach, tendsto_inf, tendsto_comap_iff,
    tendsto_principal, Function.comp_def]

/-- Both radial boundary ends of a positive-radius annulus are nontrivial filters. -/
theorem annulusRadialApproach_neBot
    (e : OpenPartialHomeomorph ℂ ℂ) (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (q : ℝ) (hq : q = r ∨ q = 1) : NeBot (annulusRadialApproach e q) := by
  have hqpos : 0 < q := by rcases hq with rfl | rfl; exact hr; exact zero_lt_one
  have hqc : q ∈ closure (Ioo r 1) := by
    rw [closure_Ioo (ne_of_lt hr1)]
    rcases hq with rfl | rfl
    · exact ⟨le_rfl, hr1.le⟩
    · exact ⟨hr1.le, le_rfl⟩
  let : NeBot (𝓝[Ioo r 1] q) := mem_closure_iff_nhdsWithin_neBot.mp hqc
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[Ioo r 1] q)
      (annulusRadialApproach e q) := by
    apply (tendsto_annulusRadialApproach_iff e q _ _).mpr
    constructor
    · have hn := (Complex.continuous_ofReal.norm.continuousAt.tendsto).mono_left
        (nhdsWithin_le_nhds (s := Ioo r 1) (a := q))
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqpos] using hn
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hs]
      change r < ‖(t : ℂ)‖ ∧ ‖(t : ℂ)‖ < 1
      change r < t ∧ t < 1 at ht
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.trans ht.1)] using ht
  exact ht.neBot

/-- Boundary radii recover their original value after a coordinate and its inverse. -/
theorem annulus_boundary_radius_roundtrip
    (e : OpenPartialHomeomorph ℂ ℂ) (q t u : ℝ)
    [NeBot (annulusRadialApproach e q)]
    (hf : Tendsto (fun z => ‖e z‖) (annulusRadialApproach e q) (𝓝 t))
    (hi : Tendsto (fun w => ‖e.symm w‖) (annulusRadialApproach e.symm t) (𝓝 u)) :
    u = q := by
  have hz : ∀ᶠ z in annulusRadialApproach e q, z ∈ e.source :=
    le_principal_iff.mp inf_le_right
  have he : Tendsto e (annulusRadialApproach e q) (annulusRadialApproach e.symm t) := by
    apply (tendsto_annulusRadialApproach_iff e.symm t _ _).mpr
    refine ⟨hf, ?_⟩
    filter_upwards [hz] with z hz
    exact e.map_source hz
  have hcomp := hi.comp he
  have hu : Tendsto (fun z : ℂ => ‖z‖) (annulusRadialApproach e q) (𝓝 u) := by
    apply hcomp.congr'
    filter_upwards [hz] with z hz
    exact congrArg norm (e.left_inv hz)
  have hq : Tendsto (fun z : ℂ => ‖z‖) (annulusRadialApproach e q) (𝓝 q) :=
    tendsto_comap.mono_left inf_le_left
  exact tendsto_nhds_unique hu hq

/-- An annulus coordinate sends its two boundary ends to distinct target ends. -/
theorem annulus_coordinate_distinct_boundary_radii
    (e : OpenPartialHomeomorph ℂ ℂ) (r s : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (ht : e.target = {z : ℂ | s < ‖z‖ ∧ ‖z‖ < 1}) :
    ∃ a b : ℝ, (a = s ∨ a = 1) ∧ (b = s ∨ b = 1) ∧ a ≠ b ∧
      Tendsto (fun z => ‖e z‖) (annulusRadialApproach e r) (𝓝 a) ∧
      Tendsto (fun z => ‖e z‖) (annulusRadialApproach e 1) (𝓝 b) := by
  obtain ⟨a, ha, hla⟩ := annulus_coordinate_uniform_boundary_radius
    e r s hr hr1 hs1 hs ht r (Or.inl rfl)
  obtain ⟨b, hb, hlb⟩ := annulus_coordinate_uniform_boundary_radius
    e r s hr hr1 hs1 hs ht 1 (Or.inr rfl)
  refine ⟨a, b, ha, hb, ?_, hla, hlb⟩
  intro hab
  obtain ⟨u, _, hlu⟩ := annulus_coordinate_uniform_boundary_radius
    e.symm s r hs0 hs1 hr1 ht hs a ha
  let : NeBot (annulusRadialApproach e r) :=
    annulusRadialApproach_neBot e r hr hr1 hs r (Or.inl rfl)
  let : NeBot (annulusRadialApproach e 1) :=
    annulusRadialApproach_neBot e r hr hr1 hs 1 (Or.inr rfl)
  have hur := annulus_boundary_radius_roundtrip e r a u hla hlu
  have hu1 := annulus_boundary_radius_roundtrip e 1 a u (hab.symm ▸ hlb) hlu
  exact (ne_of_lt hr1) (hur.symm.trans hu1)


/-- An annulus coordinate either preserves both boundary ends or exchanges them. -/
theorem annulus_coordinate_boundary_permutation
    (e : OpenPartialHomeomorph ℂ ℂ) (r s : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (ht : e.target = {z : ℂ | s < ‖z‖ ∧ ‖z‖ < 1}) :
    (Tendsto (fun z => ‖e z‖) (annulusRadialApproach e r) (𝓝 s) ∧
      Tendsto (fun z => ‖e z‖) (annulusRadialApproach e 1) (𝓝 1)) ∨
    (Tendsto (fun z => ‖e z‖) (annulusRadialApproach e r) (𝓝 1) ∧
      Tendsto (fun z => ‖e z‖) (annulusRadialApproach e 1) (𝓝 s)) := by
  obtain ⟨a, b, ha, hb, hne, hla, hlb⟩ :=
    annulus_coordinate_distinct_boundary_radii e r s hr hr1 hs0 hs1 hs ht
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact False.elim (hne rfl)
  · exact Or.inl ⟨hla, hlb⟩
  · exact Or.inr ⟨hla, hlb⟩
  · exact False.elim (hne rfl)

end MCWDClassification
