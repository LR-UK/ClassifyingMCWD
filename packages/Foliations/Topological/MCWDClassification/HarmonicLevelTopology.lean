module
public import MCWDClassification.HolomorphicLocalPower
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Tactic

/-! # Topology of local harmonic levels

Source: source/MCWD.pdf, the singular-foliation preliminaries and the
harmonic local models used in Section 4. The existing holomorphic
power-coordinate theorem gives locally path-connected level sets,
including at critical points. Connected and path-connected components
therefore agree in these local level sets.
-/
@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The zero imaginary-part level of a power is star-convex at the origin. -/
theorem starConvex_power_real_level (n : ℕ) :
    StarConvex ℝ (0 : ℂ) {z : ℂ | (z ^ n).im = 0} := by
  intro z hz a b _ _ _
  simp only [smul_zero, zero_add]
  change ((b • z) ^ n).im = 0
  change (z ^ n).im = 0 at hz
  have hbpow : ((b : ℂ) ^ n).im = 0 := by
    rw [← Complex.ofReal_pow]
    rfl
  rw [Complex.real_smul, mul_pow, Complex.mul_im, hz, hbpow]
  ring

/-- The level through a nonconstant analytic germ has arbitrarily small
path-connected open-neighbourhood sections, including at a critical point. -/
theorem exists_pathConnected_level_section
    (f : ℂ → ℂ) (x : ℂ) (hf : AnalyticAt ℂ f x)
    (hnc : ¬ ∃ c : ℂ, f =ᶠ[𝓝 x] (fun _ => c))
    (U : Set ℂ) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      IsPathConnected ({z | (f z).im = (f x).im} ∩ V) := by
  obtain ⟨n, e, hn, hxe, he0, hpower⟩ := exists_local_power_coordinate f x hf hnc
  have h0target : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source hxe
  have hsymm0 : e.symm 0 = x := by rw [← he0, e.left_inv hxe]
  have hT : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
    e.symm.isOpen_inter_preimage hU
  have h0T : (0 : ℂ) ∈ e.target ∩ e.symm ⁻¹' U := by
    exact ⟨h0target, by simpa only [mem_preimage, hsymm0] using hxU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hT 0 h0T
  let V := e.source ∩ e ⁻¹' Metric.ball 0 ε
  have hxV : x ∈ V := ⟨hxe, by simpa [he0] using hε⟩
  have hVU : V ⊆ U := by
    intro z hz
    have ht := (hball hz.2).2
    simpa only [mem_preimage, e.left_inv hz.1] using ht
  have hpc : IsPathConnected
      ({z : ℂ | (z ^ n).im = 0} ∩ Metric.ball 0 ε) :=
    ((starConvex_power_real_level n).inter
      ((convex_ball (0 : ℂ) ε).starConvex (Metric.mem_ball_self hε))).isPathConnected
      ⟨by simp [zero_pow (Nat.ne_of_gt hn)], by simpa using hε⟩
  have hmap := hpc.image' (e.symm.continuousOn.mono (fun z hz => (hball hz.2).1))
  have himage : e.symm '' ({z : ℂ | (z ^ n).im = 0} ∩ Metric.ball 0 ε) =
      {z | (f z).im = (f x).im} ∩ V := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw0, hwb⟩, rfl⟩
      have hwt : w ∈ e.target := (hball hwb).1
      have hws : e.symm w ∈ e.source := e.map_target hwt
      refine ⟨?_, hws, ?_⟩
      · change (f (e.symm w)).im = (f x).im
        change (w ^ n).im = 0 at hw0
        rw [hpower _ hws, e.right_inv hwt, Complex.add_im, hw0, add_zero]
      · simpa only [mem_preimage, e.right_inv hwt] using hwb
    · rintro ⟨hzf, hzs, hzb⟩
      refine ⟨e z, ⟨?_, hzb⟩, e.left_inv hzs⟩
      have := congrArg Complex.im (hpower z hzs)
      simp only [Complex.add_im] at this
      simp only [mem_ofPred_eq] at hzf
      change (e z ^ n).im = 0
      linarith
  refine ⟨V, e.isOpen_inter_preimage Metric.isOpen_ball, hxV, hVU, ?_⟩
  rwa [himage] at hmap


/-- A holomorphic level set, restricted to an open domain on which all germs
are nonconstant, is locally path-connected in its subspace topology. -/
theorem locallyPathConnectedSpace_imaginary_level
    (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U)
    (hnc : ∀ x ∈ U, ¬ ∃ c : ℂ, f =ᶠ[𝓝 x] (fun _ => c))
    (c : ℝ) :
    LocallyPathConnectedSpace {z : ℂ | z ∈ U ∧ (f z).im = c} := by
  let F : Set ℂ := {z | z ∈ U ∧ (f z).im = c}
  change LocallyPathConnectedSpace F
  refine ⟨fun x => ⟨fun S => ?_⟩⟩
  constructor
  · intro hS
    obtain ⟨B, hB, hBS⟩ := (mem_nhds_subtype F x S).mp hS
    obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp hB
    obtain ⟨V, hVo, hxV, hVU, hpc⟩ :=
      exists_pathConnected_level_section f x (hf x x.property.1) (hnc x x.property.1)
        (U ∩ Metric.ball x ε) (hU.inter Metric.isOpen_ball)
        ⟨x.property.1, Metric.mem_ball_self hε⟩
    let T : Set F := ((↑) : F → ℂ) ⁻¹' V
    have hpcT : IsPathConnected T := by
      apply Topology.IsInducing.subtypeVal.isPathConnected_iff.mpr
      rw [Subtype.image_preimage_coe]
      have heq : F ∩ V = {z | (f z).im = (f x).im} ∩ V := by
        ext z
        constructor
        · rintro ⟨hzF, hzV⟩
          exact ⟨hzF.2.trans x.property.2.symm, hzV⟩
        · rintro ⟨hzf, hzV⟩
          exact ⟨⟨(hVU hzV).1, hzf.trans x.property.2⟩, hzV⟩
      rwa [heq]
    refine ⟨T, ⟨(hVo.preimage continuous_subtype_val).mem_nhds hxV, hpcT⟩, ?_⟩
    intro y hy
    exact hBS (hεB (hVU hy).2)
  · rintro ⟨T, ⟨hT, _⟩, hTS⟩
    exact Filter.mem_of_superset hT hTS


/-- Connected and path-connected components agree when the carrier has a
locally path-connected subspace topology. -/
theorem pathComponentIn_eq_connectedComponentIn_of_locallyPathConnected
    {X : Type*} [TopologicalSpace X] (F : Set X)
    [LocallyPathConnectedSpace F] {x : X} (hx : x ∈ F) :
    pathComponentIn F x = connectedComponentIn F x := by
  have hpc : IsPathConnected (connectedComponentIn F x) := by
    rw [connectedComponentIn_eq_image hx, ← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent.image continuous_subtype_val
  apply Subset.antisymm
  · exact (isPathConnected_pathComponentIn hx).isConnected.isPreconnected.subset_connectedComponentIn
      (mem_pathComponentIn_self hx) pathComponentIn_subset
  · exact hpc.subset_pathComponentIn (mem_connectedComponentIn hx)
      (connectedComponentIn_subset F x)

/-- The two component conventions agree for local holomorphic level sets. -/
theorem pathComponentIn_imaginary_level
    (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U)
    (hnc : ∀ x ∈ U, ¬ ∃ c : ℂ, f =ᶠ[𝓝 x] (fun _ => c))
    (x : ℂ) (hx : x ∈ U) :
    pathComponentIn ({z | (f z).im = (f x).im} ∩ U) x =
      connectedComponentIn ({z | (f z).im = (f x).im} ∩ U) x := by
  let F : Set ℂ := {z | (f z).im = (f x).im} ∩ U
  have heq : F = {z | z ∈ U ∧ (f z).im = (f x).im} := by
    ext z
    exact and_comm
  let : LocallyPathConnectedSpace F := by
    rw [heq]
    exact locallyPathConnectedSpace_imaginary_level f U hU hf hnc (f x).im
  exact pathComponentIn_eq_connectedComponentIn_of_locallyPathConnected F ⟨rfl, hx⟩

end MCWDClassification
