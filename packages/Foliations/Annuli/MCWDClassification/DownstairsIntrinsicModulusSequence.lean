module
public import MCWDClassification.AnnularReturningCoordinates
public import MCWDClassification.DownstairsAnnulusModulusDivergence
public import MCWDClassification.IntrinsicAnnulusModulus
public import MCWDClassification.DeckReturnAndShift

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification

/-- Choose actual downstairs band components once and for all. Their
intrinsic conformal moduli tend to infinity, independently of coordinates. -/
theorem exists_downstairs_annulus_sequence_intrinsic_modulus_with_bounded_seeds
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ) (hΩ : Convex ℝ Ω)
    (φ ψ : ℂ → ℂ) (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
    (hψ : ContinuousOn ψ Ω) (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hright : ∀ z ∈ Ω, φ (ψ z) = z)
    (htrans : ∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ))
    (Ψ : ∀ n, discDeckGroup (p n) →* H)
    (hΨ : ∀ n γ z, G n (γ.val.val z) = (Ψ n γ).val.val (G n z))
    (e : ∀ n, discDeckGroup (p n))
    (he : Tendsto (fun n => (e n).val) atTop (𝓝 1))
    (hne : ∀ᶠ n in atTop, e n ≠ 1)
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n z, u n ((p n).projection z) = (φ (G n z : ℂ)).im)
    (S : Set ℂ) (hS : IsCompact S) (hSc : Convex ℝ S) (hSΩ : S ⊆ Ω)
    (a b l r : ℝ) (hab : a < b)
    (hrect : interior S = {z : ℂ | a < z.re ∧ z.re < b ∧ l < z.im ∧ z.im < r})
    (hlr : l < r)
    (hholφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : unitDisc => φ (x : ℂ)))
    (hucont : ∀ n, Continuous (u n)) :
    ∃ seedRadius : ℝ, 0 < seedRadius ∧ seedRadius < 1 ∧
    ∃ (V : ℕ → Set unitDisc) (z : ℕ → unitDisc)
      (B : ∀ n, TopologicalSpace.Opens (M n)),
      (∀ n, V n ⊆ {x : unitDisc | ‖(x : ℂ)‖ < seedRadius}) ∧
      (∀ᶠ n in atTop, z n ∈ V n ∧
        (fun x => φ (G n x : ℂ)) '' V n = interior S ∧
        (B n : Set (M n)) = connectedComponentIn
          {y | l < u n y ∧ u n y < r} ((p n).projection (z n)) ∧
        IsConnected (B n : Set (M n)) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (B n) ρ) ∧
      Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  classical
  obtain ⟨seedRadius, hseed0, hseed1, V, hseed, hV⟩ := exists_downstairs_annuli_with_diverging_modulus_with_bounded_seeds p G hG hlim H Ω hΩ
    φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne u hu S hS hSc hSΩ
    a b l r hab hrect hlr hholφ hucont
  let z : ℕ → unitDisc := fun n => if hv : (V n).Nonempty then hv.choose else discZero
  let Q (n : ℕ) (B : TopologicalSpace.Opens (M n)) : Prop :=
    (B : Set (M n)) = connectedComponentIn
      {y | l < u n y ∧ u n y < r} ((p n).projection (z n)) ∧
    IsConnected (B : Set (M n)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel B ρ
  let B : ∀ n, TopologicalSpace.Opens (M n) := fun n =>
    if h : ∃ A, Q n A then h.choose else ⊥
  have hz (n : ℕ) (hv : (V n).Nonempty) : z n ∈ V n := by
    simp only [z, dite_eq_left hv]
    exact hv.choose_spec
  have hbase : ∀ᶠ n in atTop, z n ∈ V n ∧
      (fun x => φ (G n x : ℂ)) '' V n = interior S ∧ Q n (B n) := by
    filter_upwards [hV 0] with n hn
    have hzn := hz n hn.1
    obtain ⟨A, hA, hc, t, ρ, E, ht, hρ, hρ1, hes, het, heh, heih, hrest⟩ := hn.2.2 _ hzn
    have hex : ∃ A, Q n A := ⟨A, hA, hc, ρ, hρ, hρ1, E, hes, het, heh, heih⟩
    refine ⟨hzn, hn.2.1, ?_⟩
    simp only [B, dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨seedRadius, hseed0, hseed1, V, z, B, hseed, hbase, ENNReal.tendsto_nhds_top_iff_nat.mpr ?_⟩
  intro k
  filter_upwards [hbase, hV ((k : ℝ) + 1)] with n hn hnR
  obtain ⟨A, hA, hc, t, ρ, E, ht, hρ, hρ1, hes, het, heh, heih, hm, hb⟩ := hnR.2.2 _ hn.1
  have heq : A = B n := SetLike.coe_injective (hA.trans hn.2.2.1.symm)
  subst A
  rw [conformalAnnulusModulus_eq_of_positive_model ρ hρ hρ1 ⟨E, hes, het, heh, heih⟩]
  have hle := ENNReal.ofReal_le_ofReal hb
  have hlt : (k : ℝ≥0∞) < ENNReal.ofReal ((k : ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  exact hlt.trans_le hle


theorem exists_downstairs_annulus_sequence_intrinsic_modulus
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hlim : TendstoLocallyUniformly G id atTop)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ) (hΩ : Convex ℝ Ω)
    (φ ψ : ℂ → ℂ) (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
    (hψ : ContinuousOn ψ Ω) (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hright : ∀ z ∈ Ω, φ (ψ z) = z)
    (htrans : ∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ))
    (Ψ : ∀ n, discDeckGroup (p n) →* H)
    (hΨ : ∀ n γ z, G n (γ.val.val z) = (Ψ n γ).val.val (G n z))
    (e : ∀ n, discDeckGroup (p n))
    (he : Tendsto (fun n => (e n).val) atTop (𝓝 1))
    (hne : ∀ᶠ n in atTop, e n ≠ 1)
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n z, u n ((p n).projection z) = (φ (G n z : ℂ)).im)
    (S : Set ℂ) (hS : IsCompact S) (hSc : Convex ℝ S) (hSΩ : S ⊆ Ω)
    (a b l r : ℝ) (hab : a < b)
    (hrect : interior S = {z : ℂ | a < z.re ∧ z.re < b ∧ l < z.im ∧ z.im < r})
    (hlr : l < r)
    (hholφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : unitDisc => φ (x : ℂ)))
    (hucont : ∀ n, Continuous (u n)) :
    ∃ (V : ℕ → Set unitDisc) (z : ℕ → unitDisc)
      (B : ∀ n, TopologicalSpace.Opens (M n)),
      (∀ᶠ n in atTop, z n ∈ V n ∧
        (fun x => φ (G n x : ℂ)) '' V n = interior S ∧
        (B n : Set (M n)) = connectedComponentIn
          {y | l < u n y ∧ u n y < r} ((p n).projection (z n)) ∧
        IsConnected (B n : Set (M n)) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (B n) ρ) ∧
      Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  obtain ⟨seedRadius, hseed0, hseed1, V, z, B, hseed, hbase, hmod⟩ :=
    exists_downstairs_annulus_sequence_intrinsic_modulus_with_bounded_seeds p G hG hlim H Ω hΩ
      φ ψ hφ hψ hmφ hmψ hl hright htrans Ψ hΨ e he hne u hu S hS hSc hSΩ
      a b l r hab hrect hlr hholφ hucont
  exact ⟨V, z, B, hbase, hmod⟩

end MCWDClassification
