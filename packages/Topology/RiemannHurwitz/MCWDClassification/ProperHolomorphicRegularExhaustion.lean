module
public import MCWDClassification.RegularJordanExhaustion
public import MCWDClassification.ProperHolomorphicPreimageRegularity
public import MCWDClassification.ProperHolomorphicSeededConnectivityRH
public import MCWDClassification.ProperHolomorphicRegularValues

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- The actual cofinal regular target/source exhaustions in Bolsch's
finite-degree proof. Full fibres and source compact coverings are included
in constructed connected seeds. The ORIGINAL analytic degree is fixed for
all stages; source regularity and the uniform ramification bound are proved
outputs, not fields assumed of an exhaustion. -/
theorem proper_holomorphic_regular_exhaustion
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    (hUc : IsConnected (U : Set ℂ)) (hVc : IsConnected (V : Set ℂ))
    (hm : MapsTo f U V) (hf : DifferentiableOn ℂ f U)
    (hp : IsProperMap (hm.restrict f U V)) (ho : IsOpenMap (hm.restrict f U V)) :
    ∃ d : ℕ, ∃ Ω : ℕ → Set ℂ, 0 < d ∧
      (∀ y : V, fibreMultiplicity f U y = (d : ℕ∞)) ∧
      Monotone Ω ∧ (⋃ n, Ω n) = (V : Set ℂ) ∧
      Monotone (fun n => (U : Set ℂ) ∩ f ⁻¹' Ω n) ∧
      (⋃ n, (U : Set ℂ) ∩ f ⁻¹' Ω n) = (U : Set ℂ) ∧
      ∀ n, let W := (U : Set ℂ) ∩ f ⁻¹' Ω n
        IsOpen (Ω n) ∧ IsConnected (Ω n) ∧ IsCompact (closure (Ω n)) ∧
        closure (Ω n) ⊆ V ∧ IsOpen W ∧ IsConnected W ∧
        IsCompact (closure W) ∧ closure W ⊆ U ∧
        (∀ x ∈ sphereComplement (Ω n), ∃ y ∈ sphereComplement (V : Set ℂ),
          y ∈ connectedComponentIn (sphereComplement (Ω n)) x) ∧
        (∀ x ∈ sphereComplement W, ∃ y ∈ sphereComplement (U : Set ℂ),
          y ∈ connectedComponentIn (sphereComplement W) x) ∧
        sphereConnectivity W < ⊤ ∧ sphereConnectivity (Ω n) < ⊤ ∧
        ∃ r : ℕ, totalRamification f (closure W) = (r : ℕ∞) ∧
          ((sphereConnectivity W).toNat : ℤ) - 2 =
            (d : ℤ) * (((sphereConnectivity (Ω n)).toNat : ℤ) - 2) + (r : ℤ) ∧
          r ≤ 2 * d - 2 := by
  classical
  let : ConnectedSpace V := Subtype.connectedSpace hVc
  obtain ⟨a, ha⟩ := hUc.nonempty
  let : Nonempty U := ⟨⟨a, ha⟩⟩
  let w₀ := f a
  let F := (U : Set ℂ) ∩ f ⁻¹' {w₀}
  have hFk : IsCompact F := (plane_fibre_finite_of_proper_open U V hm hf hp ho ⟨w₀, hm ha⟩).isCompact
  have haF : a ∈ F := ⟨ha, rfl⟩
  obtain ⟨K, hK, hKU⟩ := exists_compact_plane_covering U.isOpen
  have hseed (n : ℕ) : ∃ S : Set ℂ, IsCompact S ∧ IsConnected S ∧
      F ∪ K n ⊆ S ∧ S ⊆ U :=
    exists_compact_connected_plane_seed (hFk.union (hK n).1) U.isOpen hUc
      (union_subset inter_subset_left (hK n).2)
  choose S hSk hSc hKS hSU using hseed
  have hN := countable_planeCriticalValues_of_proper_open U V hm hf hp ho
  obtain ⟨Ω, b, hΩm, hΩunion, hΩdata, _, _⟩ :=
    exists_regular_jordan_exhaustion_containing_compacts V.isOpen hVc hN (fun n => f '' S n)
      (fun n => (hSk n).image_of_continuousOn (hf.continuousOn.mono (hSU n)))
      (fun n => hm.image_subset.trans' (image_mono (hSU n)))
  obtain ⟨d, hd, hdegree⟩ := exists_finite_analytic_degree_of_proper_open U V hm hf hp ho
  have hSmaps (n : ℕ) : S n ⊆ (U : Set ℂ) ∩ f ⁻¹' Ω n := by
    intro x hx
    exact ⟨hSU n hx, (hΩdata n).2.2.2.2.1 (mem_image_of_mem f hx)⟩
  have haS (n : ℕ) : a ∈ S n := hKS n (Or.inl haF)
  have hwΩ (n : ℕ) : w₀ ∈ Ω n := (hSmaps n (haS n)).2
  have hWm : Monotone (fun n => (U : Set ℂ) ∩ f ⁻¹' Ω n) := by
    intro n m hnm x hx
    exact ⟨hx.1, hΩm hnm hx.2⟩
  have hWunion : (⋃ n, (U : Set ℂ) ∩ f ⁻¹' Ω n) = (U : Set ℂ) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hn.1
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hKU.symm ▸ hx)
      exact mem_iUnion.mpr ⟨n, hSmaps n (hKS n (Or.inr hn))⟩
  refine ⟨d, Ω, hd, hdegree, hΩm, hΩunion, hWm, hWunion, ?_⟩
  intro n
  obtain ⟨hΩo, hΩc, hΩk, hΩV, _, hJ, hdis, hfront, havoid, hΩreg⟩ := hΩdata n
  have hcrit : ∀ z ∈ U, f z ∈ frontier (Ω n) → deriv f z ≠ 0 := by
    intro z hz hzf hzero
    exact disjoint_left.mp havoid hzf ⟨z, ⟨hz, hzero⟩, rfl⟩
  obtain ⟨hAeq, hWc⟩ := proper_holomorphic_full_fibre_seed_component
    U V hm hf hp ho (Ω n) hΩo hΩc hΩk hΩV (S n) (hSc n) (hSmaps n)
      (hwΩ n) (fun x hx => hKS n (Or.inl hx)) (haS n)
  obtain ⟨hWo, _, hWk, hWU, _⟩ := proper_holomorphic_preimage_component_properties
    U V hm hf hp (Ω n) hΩo hΩk hΩV (hSmaps n (haS n))
  rw [hAeq] at hWo hWk hWU
  have hWreg := proper_holomorphic_connected_full_preimage_regular U V hm hf hp ho (Ω n)
    hΩo hΩc hΩk hΩV (b n) hJ hdis hfront hcrit hWc hΩreg
  obtain ⟨d', r, _, hdegree', hcW, hcΩ, hr, hRH, hbound⟩ :=
    proper_holomorphic_seeded_compact_connectivity_RH U V hm hf hp ho (Ω n) hΩo hΩc hΩk hΩV
      (b n) hJ hdis hfront hcrit (S n) (hSc n) (hSmaps n) (hwΩ n)
      (fun x hx => hKS n (Or.inl hx)) (haS n)
  have hdd : d' = d := by
    have heq : (d' : ℕ∞) = (d : ℕ∞) :=
      (hdegree' ⟨w₀, hm ha⟩).symm.trans (hdegree ⟨w₀, hm ha⟩)
    exact_mod_cast heq
  rw [hdd] at hRH hbound
  exact ⟨hΩo, hΩc, hΩk, hΩV, hWo, hWc, hWk, hWU, hΩreg, hWreg,
    hcW, hcΩ, r, hr, hRH, hbound⟩

end MCWDClassification
