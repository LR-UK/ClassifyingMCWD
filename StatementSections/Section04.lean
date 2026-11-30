module
public import DefinitionSections.SurfaceConformalModels
public import StatementSections.Section03
public import DefinitionSections.Section04
public import TauCeti.Topology.JordanCurve.Basic
public import TauCeti.Topology.FilledHull

/-!
# Statement companion — Section 4

Source: source/MCWD.pdf.
This file preserves the paper's statements for reading and checking.
The deliberate sorry placeholders are statement-only; SectionSolutions.lean supplies
the corresponding proved declarations. This file is not selected by the
introduction-only Palomar Comparator configuration and is not a proof dependency.
-/
@[expose] public section
noncomputable section
namespace MCWDClassificationPalomar
open Set Function Filter Metric Topology TopologicalSpace MeasureTheory MCWDClassification AreaDeficit.Surfaces
open scoped Manifold ContDiff ENNReal BigOperators

/-! ## Section 4 -/

/- Paper 4.1; source/MCWD.pdf.
Limit functions

  For every k≥ 0, as n→ ∞ the functions
    gₖⁿ: 𝔻→ 𝔻 converge locally uniformly to a holomorphic function
    Gₖ: 𝔻→𝔻 with Gₖ(0)=0.
    Furthermore, Gₖ = Gₖ₊₁∘ gₖ for all k≥ 0.

    The systems F and G are
    infinitesimally eventually isometric if and only if Gₖ=id
    for all sufficiently large k. They are infinitesimally semi-contracting if and only if Gₖ→id
     locally uniformly but Gₖ≠ id for all k. The systems are
     infinitesimally
     contracting if and only if Gₖ(z)=0 for all k≥ 0 and all z∈𝔻;
     in this case, they are globally
     contracting.
-/
theorem lemma_4_1 (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z) :
    ∃ G : ℕ → unitDisc → unitDisc,
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ L.map k) ∧
      (F.InfinitesimallyEventuallyIsometric ↔ ∀ᶠ k in atTop, G k = id) ∧
      (L.toSystem.InfinitesimallyEventuallyIsometric ↔ ∀ᶠ k in atTop, G k = id) ∧
      (F.InfinitesimallySemiContracting ↔
        TendstoLocallyUniformly G id atTop ∧ ∀ k, G k ≠ id) ∧
      (L.toSystem.InfinitesimallySemiContracting ↔
        TendstoLocallyUniformly G id atTop ∧ ∀ k, G k ≠ id) ∧
      (F.InfinitesimallyContracting ↔ ∀ k u, G k u = discZero) ∧
      (L.toSystem.InfinitesimallyContracting ↔ ∀ k u, G k u = discZero) ∧
      (F.InfinitesimallyContracting → F.GloballyContracting ∧ L.toSystem.GloballyContracting) := by
  sorry

/- Paper 4.2; source/MCWD.pdf.
Infinitesimally contracting systems are globally contracting

An infinitesimally contracting non-autonomous system F of holomorphic maps between hyperbolic Riemann surfaces is globally contracting.
-/
theorem corollary_4_2 (F : HyperbolicSystem) :
    F.InfinitesimallyContracting → F.GloballyContracting := by
  sorry

/- Paper 4.3; source/MCWD.pdf.
Limit group

Suppose that the system F is infinitesimally non-contracting. Then the groups Γₙ converge geometrically to a torsion-free group $\Gamma\in \mathcal{S}$. Moreover, for every k≥ 0, there are group homomorphisms ψₖ: Γₖ→ Γₖ₊₁ and Ψₖ: Γₖ→ Γ  such that gₖ∘ γ = ψₖ(γ)∘ gₖ and Gₖ∘ γ = Ψₖ(γ)∘ Gₖ for all γ∈Γₖ.

Either Γ={id} and
   δₙ(z₀)=inj_(U_n)(zₙ)→ ∞,
   or the sequence
   δₙ(z₀) is eventually finite
   and non-increasing. The group Γ is discrete if and only if F is
   essentially thick (i.e., if and only
   if $\delta_n(z_0) \not\to 0$).
    Otherwise, Γ is a continuous one-parameter
     group as in Theorem 2.9.

  If F is infinitesimally eventually isometric, then ψₖ=Ψₖ=id for all sufficiently large k.
-/
theorem lemma_4_3 (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) :
    ∃ (G : ℕ → unitDisc → unitDisc) (Γ : ClosedSubgroup DiscAut)
      (ψ : (k : ℕ) → discDeckGroup (L.cover k) →* discDeckGroup (L.cover (k + 1)))
      (Ψ : (k : ℕ) → discDeckGroup (L.cover k) →* Γ),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ u, G k u = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ L.map k) ∧
      TendstoLocallyUniformly G id atTop ∧
      geometricallyConverges (fun n => (discDeckGroup (L.cover n) : Set DiscAut))
        (Γ : Set DiscAut) ∧
      IsTorsionFreeSubgroup Γ.toSubgroup ∧
      (∀ k γ u, L.map k (γ.val.val u) = (ψ k γ).val.val (L.map k u)) ∧
      (∀ k γ u, G k (γ.val.val u) = (Ψ k γ).val.val (G k u)) ∧
      (((Γ : Set DiscAut) = {1} ∧
          Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤)) ∨
        ∃ N : ℕ, (∀ n ≥ N, F.orbitInjectivityRadius n z < ⊤) ∧
          ∀ m ≥ N, ∀ n ≥ m, F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z) ∧
      (DiscreteTopology Γ ↔ F.EssentiallyThick) ∧
      (DiscreteTopology Γ ↔
        ¬ Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) ∧
      (¬ DiscreteTopology Γ →
        ConformallyConjugateToTranslations Γ translationHalfPlane ∨
          ∃ height : ℝ, 0 < height ∧
            ConformallyConjugateToTranslations Γ (translationStrip height)) ∧
      (F.InfinitesimallyEventuallyIsometric → ∃ N : ℕ, ∀ k ≥ N,
        (∀ γ : discDeckGroup (L.cover k), (ψ k γ).val = γ.val) ∧
        (∀ γ : discDeckGroup (L.cover k), (Ψ k γ).val = γ.val)) := by
  sorry

/- Paper 4.4; source/MCWD.pdf.
If the system F is infinitesimally eventually isometric and essentially thin, then, for all sufficiently large n, Uₙ is doubly connected and fₙ: Uₙ→ Uₙ₊₁ is a finite-degree covering map.
-/
theorem corollary_4_4 (F : HyperbolicSystem)
    (hF : F.InfinitesimallyEventuallyIsometric) (hthin : F.EssentiallyThin) :
    ∃ N : ℕ, ∀ n ≥ N, MCWDClassificationPalomar.IsDoublyConnected (F.U n) ∧
      IsCoveringMap (F.map n) ∧ Surjective (F.map n) ∧
      ∀ y : F.U (n + 1), Finite {x : F.U n // F.map n x = y} := by
  sorry


/- Paper 4.5; source/MCWD.pdf.
Foliations for essentially thin non-contracting systems

For every k ≥ 0, the pullback 𝓕̃ₖ of the limit foliation 𝓕 under Gₖ is a
harmonic singular foliation invariant under Γₖ. Its image 𝓕ₖ under πₖ is a
harmonic singular foliation of Uₖ, and fₖ maps 𝓕ₖ to 𝓕ₖ₊₁.

Similarly, the pullback ℒ̃ₖ of the transverse limit foliation ℒ is a harmonic
singular foliation of 𝔻, and its image ℒₖ under πₖ is a harmonic singular
foliation of Uₖ.

The downstairs foliations depend only on the system F, independently of
the choice of base point and preferred lift.
-/
theorem theorem_4_5
    (F : HyperbolicSystem) (z : F.U 0) (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (Ψ : (n : ℕ) → discDeckGroup (P.cover n) →* H),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ x, G k x = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ P.map k) ∧
      TendstoLocallyUniformly G id atTop ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H ∧
      (∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a)) ∧
    ∃ (φ : C(unitDisc, ℂ))
      (C L : (n : ℕ) → SingularFoliation (F.U n))
      (Cu Lu : ℕ → SingularFoliation unitDisc),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧ Injective φ ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
      (∀ n, (C n).IsHarmonic ∧ (L n).IsHarmonic ∧
        (Cu n).IsHarmonic ∧ (Lu n).IsHarmonic) ∧
      (∀ n,
        (∀ a, (Cu n).leaf a = levelComponent (fun b => (φ (G n b)).im) a) ∧
        (∀ a, (Lu n).leaf a = levelComponent (fun b => (φ (G n b)).re) a) ∧
        (∀ (γ : discDeckGroup (P.cover n)) a,
          γ.val.val '' (Cu n).leaf a = (Cu n).leaf (γ.val.val a) ∧
          γ.val.val '' (Lu n).leaf a = (Lu n).leaf (γ.val.val a)) ∧
        (∀ a, (C n).leaf ((P.cover n).projection a) = (P.cover n).projection '' (Cu n).leaf a) ∧
        (∀ a, (L n).leaf ((P.cover n).projection a) = (P.cover n).projection '' (Lu n).leaf a) ∧
        (∀ a, (C n).leaf ((P.cover n).projection a) =
          (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a) ∧
        (∀ a, (L n).leaf ((P.cover n).projection a) =
          (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a) ∧
        (∀ x, MapsTo (F.map n) ((C n).leaf x) ((C (n + 1)).leaf (F.map n x))) ∧
        (∀ x, MapsTo (F.map n) ((L n).leaf x) ((L (n + 1)).leaf (F.map n x)))) ∧
      ∀ (w : F.U 0) (Q : PreferredDiscLift F w)
        (J : ℕ → unitDisc → unitDisc) (B : ClosedSubgroup DiscAut)
        (ψ : unitDisc → ℂ) (D K : (n : ℕ) → SingularFoliation (F.U n)),
        (∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate Q.map k n) (J k) atTop) →
        EventuallyGeometricallyConverges
          (fun n => (discDeckGroup (Q.cover n) : Set DiscAut)) B →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ → Injective ψ →
        (∀ γ : B, ∃ t : ℝ, ∀ a, ψ (γ.val.val a) = ψ a + (t : ℂ)) →
        (∀ t : ℝ, ∃ γ : B, ∀ a, ψ (γ.val.val a) = ψ a + (t : ℂ)) →
        (∀ n a, (D n).leaf ((Q.cover n).projection a) =
          (Q.cover n).projection '' levelComponent (fun b => (ψ (J n b)).im) a) →
        (∀ n a, (K n).leaf ((Q.cover n).projection a) =
          (Q.cover n).projection '' levelComponent (fun b => (ψ (J n b)).re) a) →
        ∀ n x, (C n).leaf x = (D n).leaf x ∧ (L n).leaf x = (K n).leaf x := by
  sorry

/- Paper 4.6; source/MCWD.pdf.
Dynamical properties of the foliations

Let z,w∈ U₀ be such that zₙ≔ f₀ⁿ(z)≠ f₀ⁿ(w)≕ wₙ for all n≥ 0. Set dₙ(z,w)≔ d_(U_n)(zₙ,wₙ)≠ 0.

Then lim_(n→∞) dₙ(z,w) = 0 if and only if zₙ and wₙ belong to the same leaf of $\downF_{n}$ for sufficiently large n.

If F and G are infinitesimally eventually isometric, the sequence (dₙ(z,w))ₙ₌₀^∞ is eventually constant if and only if zₙ and wₙ belong to the same leaf of $\downL_n$ for sufficiently large n.

  In all other cases,
   dₙ(z,w) converges nontrivially
    to a positive limit as n→∞.
-/
theorem theorem_4_6
    (F : HyperbolicSystem) (z : F.U 0) (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ x, G k x = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ P.map k) ∧
      TendstoLocallyUniformly G id atTop ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H ∧
    ∃ (φ : unitDisc → ℂ) (C L : (n : ℕ) → SingularFoliation (F.U n)),
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧ Injective φ ∧
    (∀ γ : H, ∃ t : ℝ, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
    (∀ t : ℝ, ∃ γ : H, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
    (∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a) ∧
    (∀ n a, (L n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a) ∧
    (∀ n, (C n).IsHarmonic ∧ (L n).IsHarmonic) ∧
    ∀ x y : F.U 0, (∀ n, F.orbit x n ≠ F.orbit y n) →
    (Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) ↔
      ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n)) ∧
    (F.InfinitesimallyEventuallyIsometric →
      ((∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c) ↔
        ∀ᶠ n in atTop, F.orbit y n ∈ (L n).leaf (F.orbit x n))) ∧
    ((¬ ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n)) →
      0 < F.orbitDistanceLimit x y ∧
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 (F.orbitDistanceLimit x y)) ∧
      ((¬ F.InfinitesimallyEventuallyIsometric ∨
          ¬ ∀ᶠ n in atTop, F.orbit y n ∈ (L n).leaf (F.orbit x n)) →
        ¬ ∃ c : ℝ, ∀ᶠ n in atTop, F.orbitDistance n x y = c)) := by
  sorry

/- Paper 4.7; source/MCWD.pdf.
Annuli

Let K⊂ U₀ be compact and connected, and not
contained in a leaf of $\downF_0$. Then there is n₀=n₀(K)≥ 0 such that,
for every n≥ n₀, all leaves of $\downF_n$ intersecting f₀ⁿ(K) are
homotopically non-trivial simple closed curves. The union Aₙ(K)⊂ Uₙ of all leaves of $\downF_n$ intersecting f₀ⁿ(K) forms a
homotopically non-trivial closed annulus with Mod Aₙ(K)→∞ as n→∞, and fₙ: Aₙ(K)→ Aₙ₊₁(K) is a covering map for every n≥ n₀.
-/
theorem theorem_4_7
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut) (c : C(unitDisc, ℂ))
      (D : (n : ℕ) → SingularFoliation (F.U n)) (N : ℕ),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧
      (∀ n, (D n).IsHarmonic) ∧
      ((∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (G n) atTop) ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut) ∧
      Injective c ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      ∀ n a, (D n).leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) ∧
      ∀ K : Set (F.U 0), IsCompact K → IsConnected K → (¬ ∃ x : F.U 0, K ⊆ (D 0).leaf x) →
        ∃ B : (n : ℕ) → TopologicalSpace.Opens (F.U (n + N)),
          (∀ᶠ n in atTop,
            (∀ x ∈ K, TauCeti.IsJordanCurve ((D (n + N)).leaf (F.orbit x (n + N))) ∧
              homotopicallyNontrivialSubset ((D (n + N)).leaf (F.orbit x (n + N)))) ∧
            homotopicallyNontrivialSubset ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ∧
            IsCompact ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ∧
            (∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
              (((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ≃ₜ
                {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β})) ∧
            interior ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) = B n ∧
            (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =
              closure (B n : Set (F.U (n + N))) ∧
            ∃ hmap : MapsTo (F.map (n + N))
                ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K))
                ((D (n + N + 1)).saturation ((fun x => F.orbit x (n + N + 1)) '' K)),
              IsCoveringMap (fun x : (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =>
                (⟨F.map (n + N) x, hmap x.property⟩ :
                  (D (n + N + 1)).saturation ((fun x => F.orbit x (n + N + 1)) '' K))) ∧
              Surjective (fun x : (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =>
                (⟨F.map (n + N) x, hmap x.property⟩ :
                  (D (n + N + 1)).saturation ((fun x => F.orbit x (n + N + 1)) '' K)))) ∧
          Tendsto (fun n => surfaceAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  sorry

/- Paper 4.8; source/MCWD.pdf.
Suppose that F is infinitesimally eventually isometric or infinitesimally
 semi-contracting, and let z∈ U₀. Then

\begin{equation} \cl_{U_0}(\GO_0(z)) \defeq \overline{\GO_0(z)}\cap U_0 = \pi_0\bigl( G_0^{-1}( \Gamma(G_0(\zeta)))\bigr),
    \end{equation}

where ζ∈ π₀⁻¹(z).

In particular, if F is essentially thick, then the grand orbit
 $\GO_0(z)$ is discrete.
 If F is essentially thin, then for every z∈ U₀, the grand orbit $\GO_0(z)$ is not discrete but nowhere dense.
-/
theorem proposition_4_8 (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (hF : F.InfinitesimallyEventuallyIsometric ∨ F.InfinitesimallySemiContracting) :
    ∃ (G : ℕ → unitDisc → unitDisc) (Γ : ClosedSubgroup DiscAut),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ x, G k x = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop) ∧
      geometricallyConverges (fun n => (discDeckGroup (L.cover n) : Set DiscAut))
        (Γ : Set DiscAut) ∧
      (∀ a : unitDisc, closure (F.grandOrbit ((L.cover 0).projection a)) =
        (L.cover 0).projection '' ((G 0) ⁻¹' {v | ∃ γ : Γ, γ.val.val (G 0 a) = v})) ∧
      (F.EssentiallyThick → ∀ w : F.U 0, IsDiscrete (F.grandOrbit w)) ∧
      (F.EssentiallyThin → ∀ w : F.U 0, ¬ IsDiscrete (F.grandOrbit w) ∧
        interior (closure (F.grandOrbit w)) = ∅) := by
  sorry


end MCWDClassificationPalomar
