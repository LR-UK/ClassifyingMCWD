module
public import MCWDClassification.ProjectedCoordinateFoliations

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Both coordinate foliations descend when the holomorphic potential
changes by real translations under deck transformations. -/
theorem exists_projected_coordinate_foliations
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (q : unitDisc → ℂ)
    (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (hn : ¬ ∃ c : ℂ, ∀ a, q a = c)
    (ht : ∀ γ : discDeckGroup p, ∃ t : ℝ, ∀ a,
      q (γ.val.val a) = q a + (t : ℂ)) :
    ∃ C L : SingularAnalyticFoliation M,
      (∀ a, C.leaf (p.projection a) =
        p.projection '' levelComponent (fun b => (q b).im) a) ∧
      (∀ a, L.leaf (p.projection a) =
        p.projection '' levelComponent (fun b => (q b).re) a) := by
  obtain ⟨C, hC⟩ := exists_projected_coordinate_foliation p q hq hn (by
    intro γ
    obtain ⟨t, ht⟩ := ht γ
    exact ⟨0, fun a => by simp [ht a]⟩)
  have hrot : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun a => Complex.I * q a) :=
    ((show Differentiable ℂ (fun z : ℂ => Complex.I * z) from
      differentiable_id.const_mul Complex.I).mdifferentiable).comp hq
  have hnrot : ¬ ∃ c : ℂ, ∀ a, Complex.I * q a = c := by
    rintro ⟨c, hc⟩
    apply hn
    refine ⟨-Complex.I * c, ?_⟩
    intro a
    rw [← hc a]
    simp [← mul_assoc]
  obtain ⟨L, hL⟩ := exists_projected_coordinate_foliation p
    (fun a => Complex.I * q a) hrot hnrot (by
      intro γ
      obtain ⟨t, ht⟩ := ht γ
      exact ⟨t, fun a => by simp [ht a, Complex.mul_im]⟩)
  refine ⟨C, L, hC, ?_⟩
  intro a
  simpa [Complex.mul_im] using hL a

/-- The existence, deck invariance and surface descent parts of the
paper's two-foliation construction, from its preceding limit-map data.
Independence of those choices and dynamical conclusions are separate. -/
theorem exists_limit_map_foliations_and_descent
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (H : ClosedSubgroup DiscAut)
    (φ : C(unitDisc, ℂ)) (G : C(unitDisc, unitDisc))
    (hφhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hφinj : Injective φ)
    (hGhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hGn : ¬ ∃ a : unitDisc, ∀ x, G x = a)
    (Ψ : discDeckGroup p →* H)
    (hG : ∀ γ x, G (γ.val.val x) = (Ψ γ).val.val (G x))
    (hφ : ∀ γ : H, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ)) :
    ∃ (C L : SingularAnalyticFoliation unitDisc)
      (D E : SingularAnalyticFoliation M),
      (∀ a, C.leaf a = levelComponent (fun b => (φ (G b)).im) a) ∧
      (∀ a, L.leaf a = levelComponent (fun b => (φ (G b)).re) a) ∧
      (∀ (γ : discDeckGroup p) a,
        γ.val.val '' C.leaf a = C.leaf (γ.val.val a) ∧
        γ.val.val '' L.leaf a = L.leaf (γ.val.val a)) ∧
      (∀ a, D.leaf (p.projection a) = p.projection '' C.leaf a) ∧
      (∀ a, E.leaf (p.projection a) = p.projection '' L.leaf a) := by
  obtain ⟨C, L, hC, hL, hi⟩ := exists_deck_invariant_coordinate_foliations
    p H φ G hφhol hφinj hGhol hGn Ψ hG hφ
  obtain ⟨D, E, hD, hE⟩ := exists_projected_coordinate_foliations p (φ ∘ G)
    (hφhol.comp hGhol) (coordinate_comp_nonconstant φ hφinj G hGn) (by
      intro γ
      obtain ⟨t, ht⟩ := hφ (Ψ γ)
      refine ⟨t, ?_⟩
      intro a
      dsimp only [comp_apply]
      rw [hG γ a, ht (G a)])
  refine ⟨C, L, D, E, hC, hL, hi, ?_, ?_⟩
  · intro a
    simpa only [hC, comp_apply] using hD a
  · intro a
    simpa only [hL, comp_apply] using hE a

/-- A commuting map of coverings with compatible scalar coordinates maps
each projected connected leaf into the corresponding projected leaf. This
states inclusion, not equality of whole leaf images. -/
theorem mapsTo_projected_coordinate_leaf
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]
    (p : DiscCover M) (r : DiscCover N)
    (u v : unitDisc → ℝ) (g : unitDisc → unitDisc) (f : M → N)
    (hg : Continuous g) (hrec : ∀ a, u a = v (g a))
    (hcomm : ∀ a, f (p.projection a) = r.projection (g a))
    (C : SingularAnalyticFoliation M) (D : SingularAnalyticFoliation N)
    (hC : ∀ a, C.leaf (p.projection a) = p.projection '' levelComponent u a)
    (hD : ∀ a, D.leaf (r.projection a) = r.projection '' levelComponent v a)
    (x : M) : MapsTo f (C.leaf x) (D.leaf (f x)) := by
  obtain ⟨a, rfl⟩ := p.surjective x
  rw [hC a, hcomm a, hD (g a)]
  rintro y ⟨b, hb, rfl⟩
  exact ⟨g b, mapsTo_levelComponent u v g hg hrec a hb, (hcomm b).symm⟩
end MCWDClassification
