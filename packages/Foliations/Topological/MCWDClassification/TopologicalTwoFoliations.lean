module
public import MCWDClassification.Sections.Section04Foliations
public import MCWDClassification.HarmonicTopologicalConversion
public import MCWDClassification.DiscProjectedLeafPaths
/-! # Harmonic pronged foliations from the limit-coordinate construction

Source: source/MCWD.pdf, Section 4. The existing coordinate construction,
covering projections and proof of independence are retained. Path-connectedness
and pointed pronged charts identify the same canonical leaves; harmonicity
is stated separately from the topological foliation structure.
-/
@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
theorem topological_two_foliation_sequences_choice_independent
    {F : HyperbolicSystem} {z w : F.U 0}
    (P : PreferredDiscLift F z) (Q : PreferredDiscLift F w)
    (G H : ℕ → unitDisc → unitDisc)
    (hG : ∀ k a, Tendsto (fun n => liftedDiscIterate P.map k n a) atTop (𝓝 (G k a)))
    (hH : ∀ k a, Tendsto (fun n => liftedDiscIterate Q.map k n a) atTop (𝓝 (H k a)))
    (A B : ClosedSubgroup DiscAut)
    (hA : EventuallyGeometricallyConverges (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) A)
    (hB : EventuallyGeometricallyConverges (fun n => (discDeckGroup (Q.cover n) : Set DiscAut)) B)
    (φ ψ : unitDisc → ℂ)
    (hφhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hψhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ)
    (hφinj : Injective φ) (hψinj : Injective ψ)
    (hφtrans : ∀ γ : A, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ))
    (hφfull : ∀ t : ℝ, ∃ γ : A, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ))
    (hψtrans : ∀ γ : B, ∃ t : ℝ, ∀ x, ψ (γ.val.val x) = ψ x + (t : ℂ))
    (hψfull : ∀ t : ℝ, ∃ γ : B, ∀ x, ψ (γ.val.val x) = ψ x + (t : ℂ))
    (C L D K : ∀ n, TopologicalSingularFoliation (F.U n))
    (hC : ∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a)
    (hL : ∀ n a, (L n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a)
    (hD : ∀ n a, (D n).leaf ((Q.cover n).projection a) =
      (Q.cover n).projection '' levelComponent (fun b => (ψ (H n b)).im) a)
    (hK : ∀ n a, (K n).leaf ((Q.cover n).projection a) =
      (Q.cover n).projection '' levelComponent (fun b => (ψ (H n b)).re) a) :
    ∀ n x, (C n).leaf x = (D n).leaf x ∧ (L n).leaf x = (K n).leaf x := by
  obtain ⟨e, E, he, hmaps, hgroups⟩ :=
    P.exists_limit_maps_and_groups_comparison Q G H hG hH A B hA hB
  obtain ⟨a, b, ha, hab⟩ := translation_coordinates_affine_under_conjugacy A B E hgroups
    φ ψ hφhol hψhol hφinj hψinj hφtrans hφfull hψtrans hψfull
  intro n x
  obtain ⟨v, rfl⟩ := (P.cover n).surjective x
  have hp (u : unitDisc) : (Q.cover n).projection ((e n).val u) =
      (P.cover n).projection u := congrFun (he n) u
  have hcoord (u : unitDisc) : ψ (H n ((e n).val u)) =
      (a : ℂ) * φ (G n u) + b := by
    rw [← hmaps n u]
    exact hab (G n u)
  have himages := projected_coordinate_leaves_eq_of_affine_cover_change
    (P.cover n).projection (Q.cover n).projection (e n).val hp
    (fun u => φ (G n u)) (fun u => ψ (H n u)) a b ha hcoord v
  constructor
  · calc
      (C n).leaf ((P.cover n).projection v) =
          (P.cover n).projection '' levelComponent (fun u => (φ (G n u)).im) v := hC n v
      _ = (Q.cover n).projection '' levelComponent (fun u => (ψ (H n u)).im) ((e n).val v) := himages.1
      _ = (D n).leaf ((Q.cover n).projection ((e n).val v)) := (hD n _).symm
      _ = (D n).leaf ((P.cover n).projection v) := congrArg (D n).leaf (hp v)
  · calc
      (L n).leaf ((P.cover n).projection v) =
          (P.cover n).projection '' levelComponent (fun u => (φ (G n u)).re) v := hL n v
      _ = (Q.cover n).projection '' levelComponent (fun u => (ψ (H n u)).re) ((e n).val v) := himages.2
      _ = (K n).leaf ((Q.cover n).projection ((e n).val v)) := (hK n _).symm
      _ = (K n).leaf ((P.cover n).projection v) := congrArg (K n).leaf (hp v)


theorem topological_foliation_sequences
    (F : HyperbolicSystem) (z : F.U 0) (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (Ψ : ∀ n, discDeckGroup (P.cover n) →* H),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ x, G k x = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ P.map k) ∧
      TendstoLocallyUniformly G id atTop ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H ∧
      (∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a)) ∧
    ∃ (φ : C(unitDisc, ℂ))
      (C L : ∀ n, TopologicalSingularFoliation (F.U n))
      (Cu Lu : ℕ → TopologicalSingularFoliation unitDisc),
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
        (ψ : unitDisc → ℂ) (D K : ∀ n, TopologicalSingularFoliation (F.U n)),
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

  obtain ⟨G, H, Ψ, hG, ht, hg, hΨ, φ, C, L, Cu, Lu,
      hφ, hinj, htrans, hfull, hfol, _hind⟩ :=
    theorem_4_5 F z P hF hthin
  have hhol (n : ℕ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun a => φ (G n a)) :=
    hφ.comp (hG n).1
  have hnon (n : ℕ) : ¬ ∃ c : ℂ, ∀ a, φ (G n a) = c :=
    coordinate_comp_nonconstant φ hinj (G n) (hG n).2.2.1
  have hpCu (n : ℕ) (a : unitDisc) : IsPathConnected ((Cu n).leaf a) := by
    rw [(hfol n).1 a]
    exact disc_holomorphic_imaginary_level_isPathConnected _ (hhol n) (hnon n) a
  have hpLu (n : ℕ) (a : unitDisc) : IsPathConnected ((Lu n).leaf a) := by
    rw [(hfol n).2.1 a]
    exact disc_holomorphic_real_level_isPathConnected _ (hhol n) (hnon n) a
  have hpC (n : ℕ) (x : F.U n) : IsPathConnected ((C n).leaf x) := by
    obtain ⟨a, rfl⟩ := (P.cover n).surjective x
    rw [(hfol n).2.2.2.1 a]
    exact (hpCu n a).image (P.cover n).holomorphic.continuous
  have hpL (n : ℕ) (x : F.U n) : IsPathConnected ((L n).leaf x) := by
    obtain ⟨a, rfl⟩ := (P.cover n).surjective x
    rw [(hfol n).2.2.2.2.1 a]
    exact (hpLu n a).image (P.cover n).holomorphic.continuous
  let C' := fun n => (C n).toTopological (hpC n)
  let L' := fun n => (L n).toTopological (hpL n)
  let Cu' := fun n => (Cu n).toTopological (hpCu n)
  let Lu' := fun n => (Lu n).toTopological (hpLu n)
  refine ⟨G, H, Ψ, hG, ht, hg, hΨ, φ, C', L', Cu', Lu',
    hφ, hinj, htrans, hfull, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(C n).toTopological_isHarmonic (hpC n),
      (L n).toTopological_isHarmonic (hpL n),
      (Cu n).toTopological_isHarmonic (hpCu n),
      (Lu n).toTopological_isHarmonic (hpLu n)⟩
  · exact hfol
  · intro w Q J B ψ D K hJ hB hψ hiψ htψ hfψ hD hK
    exact topological_two_foliation_sequences_choice_independent P Q G J
      (fun k a => (hG k).2.2.2.1.tendstoLocallyUniformlyOn.tendsto_at (mem_univ a))
      (fun k a => (hJ k).tendstoLocallyUniformlyOn.tendsto_at (mem_univ a))
      H B hg hB φ ψ hφ hψ hinj hiψ htrans hfull htψ hfψ C' L' D K
      (fun n => (hfol n).2.2.2.2.2.1)
      (fun n => (hfol n).2.2.2.2.2.2.1) hD hK

end MCWDClassification
