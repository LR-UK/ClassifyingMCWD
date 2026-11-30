module
public import MCWDClassification.Prop52AffineHalflineNormalization
public import MCWDClassification.HarmonicUnionRange
public import MCWDClassification.DescendedHarmonicRange
public import MCWDClassification.BoundaryStripCoordinates
public import MCWDClassification.DiscLocallyUniformConvergence

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric Complex AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Surjective covering descent and a common affine height formula retain
exactly the union range needed by the manuscript's normalisation. -/
theorem iUnion_range_affine_cover_height
    (X : ℕ → Type*) (Y : Type*) (p : ∀ n, Y → X n) (hp : ∀ n, Surjective (p n))
    (u : ∀ n, X n → ℝ) (h : ℕ → Y → ℝ) (α β : ℝ)
    (hdesc : ∀ n a, u n (p n a) = α * h n a + β) :
    (⋃ n, range (u n)) = (fun t : ℝ => α * t + β) '' (⋃ n, range (h n)) := by
  rw [iUnion_range_eq_of_surjective_descent X Y p hp u (fun n a => α * h n a + β) hdesc]
  ext y
  constructor
  · intro hy
    obtain ⟨n, a, rfl⟩ := mem_iUnion.mp hy
    exact ⟨h n a, mem_iUnion.mpr ⟨n, mem_range_self a⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨n, a, rfl⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨n, a, rfl⟩

/-- A continuous height with open range attains its entire range across
the actual preferred limits tending to identity. -/
theorem iUnion_range_height_of_tail_identity
    (G : ℕ → unitDisc → unitDisc) (hG : ∀ n, Continuous (G n))
    (ht : TendstoLocallyUniformly G id atTop) (h : unitDisc → ℝ)
    (hc : Continuous h) (ho : IsOpen (range h)) :
    (⋃ n, range (fun a => h (G n a))) = range h := by
  let : PreconnectedSpace unitDisc := isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected
  apply iUnion_range_eq_of_pointwise_limit_open_range (fun n a => h (G n a)) h
    (fun n => hc.comp (hG n)) ho
  · intro a
    exact hc.continuousAt.tendsto.comp
      ((tendstoLocallyUniformlyOn_univ.mpr ht).tendsto_at (mem_univ a))
  · intro n y hy
    obtain ⟨a, rfl⟩ := hy
    exact mem_range_self (G n a)

/-- Exact range of the standard half-plane height. -/
theorem boundaryCayley_height_range (a : Circle) :
    range (fun z : unitDisc => (boundaryCayley a z).im) = Ioi (0 : ℝ) := by
  apply imaginary_range_halfPlane
  apply Subset.antisymm
  · rintro w ⟨z, rfl⟩
    exact boundaryCayley_mapsTo a z.property
  · intro w hw
    exact ⟨⟨boundaryCayleyInv a w, boundaryCayleyInv_mapsTo a hw⟩,
      boundaryCayley_boundaryCayleyInv a hw⟩

/-- Exact range of the standard strip height. -/
theorem boundaryStrip_height_range (a : Circle) (x : ℝ) :
    range (fun z : unitDisc => (boundaryStrip a x z).im) = Ioo (0 : ℝ) Real.pi := by
  apply imaginary_range_strip _ Real.pi
  apply Subset.antisymm
  · rintro w ⟨z, rfl⟩
    exact boundaryStrip_mapsTo a x z.property
  · intro w hw
    exact ⟨⟨boundaryStripInv a x w, boundaryStripInv_mapsTo a x hw⟩,
      boundaryStrip_boundaryStripInv a x hw⟩

/-- An affine map onto the normalised interval permutes its two endpoints.
Both endpoint orientations are retained, as allowed in Theorem5.1. -/
theorem affine_interval_image_normalization (L α β : ℝ) (hL : 0 < L)
    (himage : (fun t : ℝ => α * t + β) '' Ioo (0 : ℝ) L = Ioo (0 : ℝ) 1) :
    (β = 0 ∧ α * L = 1) ∨ (β = 1 ∧ α * L = -1) := by
  have hpos : ∀ t ∈ Ioo (0 : ℝ) L, 0 < α * t + β := by
    intro t ht
    exact (himage ▸ mem_image_of_mem (fun t : ℝ => α * t + β) ht).1
  have hupper : ∀ t ∈ Ioo (0 : ℝ) L, α * t + β < 1 := by
    intro t ht
    exact (himage ▸ mem_image_of_mem (fun t : ℝ => α * t + β) ht).2
  have hsmallValue (ε : ℝ) (hε : 0 < ε) :
      ∃ y ∈ Ioo (0 : ℝ) 1, y < ε := by
    let y := min (ε / 2) (1 / 2 : ℝ)
    refine ⟨y, ⟨lt_min (half_pos hε) (by norm_num), ?_⟩, ?_⟩
    · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) L, α * t + β < ε := by
    intro ε hε
    obtain ⟨y, hy, hyε⟩ := hsmallValue ε hε
    obtain ⟨t, ht, heq⟩ := himage.symm ▸ hy
    exact ⟨t, ht, by linarith⟩
  have hposR : ∀ t ∈ Ioo (0 : ℝ) L, 0 < (-α) * t + (1 - β) := by
    intro t ht
    linarith [hupper t ht]
  have hsmallR : ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) L, (-α) * t + (1 - β) < ε := by
    intro ε hε
    obtain ⟨y, hy, hyε⟩ := hsmallValue ε hε
    have hy' : 1 - y ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hy.1, hy.2]
    obtain ⟨t, ht, heq⟩ := himage.symm ▸ hy'
    exact ⟨t, ht, by linarith⟩
  rcases prop52_positive_affine_interval_polarity L α β hL hpos hsmall with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · rcases prop52_positive_affine_interval_polarity L (-α) (1 - β) hL hposR hsmallR
      with ⟨hαR, hβR⟩ | ⟨hαR, hβR⟩
    · linarith
    · exact Or.inl ⟨hβ, by nlinarith⟩
  · rcases prop52_positive_affine_interval_polarity L (-α) (1 - β) hL hposR hsmallR
      with ⟨hαR, hβR⟩ | ⟨hαR, hβR⟩
    · exact Or.inr ⟨by linarith, by nlinarith⟩
    · linarith

/-- Full positive-half-line normalisation fixes the affine intercept and
orientation, while leaving its positive multiplicative scale free. -/
theorem affine_halfline_image_normalization (α β : ℝ)
    (himage : (fun t : ℝ => α * t + β) '' Ioi (0 : ℝ) = Ioi (0 : ℝ)) :
    0 < α ∧ β = 0 := by
  apply prop52_positive_affine_halfline_normalization α β
  · intro t ht
    change α * t + β ∈ Ioi (0 : ℝ)
    rw [← himage]
    exact mem_image_of_mem (fun t : ℝ => α * t + β) ht
  · intro ε hε
    have hhalf : ε / 2 ∈ Ioi (0 : ℝ) := half_pos hε
    obtain ⟨t, ht, heq⟩ := himage.symm ▸ hhalf
    exact ⟨t, ht, by linarith⟩

/-- A bounded interval cannot have an affine image equal to the positive
half-line. This distinguishes the normalised harmonic models. -/
theorem affine_interval_image_ne_halfline (L α β : ℝ) (hL : 0 < L) :
    (fun t : ℝ => α * t + β) '' Ioo (0 : ℝ) L ≠ Ioi (0 : ℝ) := by
  intro heq
  let y := |α| * L + |β| + 1
  have hy : y ∈ Ioi (0 : ℝ) := by
    change 0 < |α| * L + |β| + 1
    positivity
  obtain ⟨t, ht, hval⟩ := heq.symm ▸ hy
  have hbound : α * t ≤ |α| * L := by
    calc
      α * t ≤ |α * t| := le_abs_self _
      _ = |α| * t := by rw [abs_mul, abs_of_pos ht.1]
      _ ≤ |α| * L := mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg α)
  dsimp [y] at hval
  linarith [le_abs_self β]

/-- An affine image of the whole positive half-line cannot be the bounded
normalised interval, including either orientation. -/
theorem affine_halfline_image_ne_interval (α β : ℝ) :
    (fun t : ℝ => α * t + β) '' Ioi (0 : ℝ) ≠ Ioo (0 : ℝ) 1 := by
  intro heq
  have hp : ∀ t : ℝ, 0 < t → 0 < α * t + β := by
    intro t ht
    have h : α * t + β ∈ Ioo (0 : ℝ) 1 := heq ▸ mem_image_of_mem _ ht
    exact h.1
  have hs : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ α * t + β < ε := by
    intro ε hε
    let y := min (ε / 2) (1 / 2 : ℝ)
    have hy : y ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · exact lt_min (half_pos hε) (by norm_num)
      · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hyε : y < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨t, ht, hval⟩ := heq.symm ▸ hy
    exact ⟨t, ht, by linarith⟩
  obtain ⟨hα, hβ⟩ := prop52_positive_affine_halfline_normalization α β hp hs
  have ht : 0 < (2 : ℝ) / α := div_pos (by norm_num) hα
  have h : α * (2 / α) + β ∈ Ioo (0 : ℝ) 1 := heq ▸ mem_image_of_mem _ ht
  have hv : α * (2 / α) + β = 2 := by
    rw [hβ]
    field_simp [hα.ne']
    ring
  rw [hv] at h
  linarith [h.2]

/-- Solve the one common affine relation for the chosen harmonic value. -/
theorem solve_affine_height (α β μ ν u t : ℝ) (hα : α ≠ 0)
    (h : α * u + β = μ * t + ν) :
    u = (μ / α) * t + (ν - β) / α := by
  field_simp [hα]
  nlinarith

end MCWDClassification
