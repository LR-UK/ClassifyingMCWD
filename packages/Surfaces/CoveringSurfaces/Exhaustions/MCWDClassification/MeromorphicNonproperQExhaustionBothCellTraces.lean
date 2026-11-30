module
public import MCWDClassification.MeromorphicRegularPreimageConnectivity
public import MCWDClassification.MeromorphicCountableCriticalValues
public import MCWDClassification.ComplexIndexedQExhaustionBothCellTraces
public import MCWDClassification.CompactConnectedPlaneSeeds
public import MCWDClassification.RegularExhaustionConnectivityLimit
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Function Filter MeasureTheory Schoenflies
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Bolsch's stronger actual nested regular target/source exhaustion with
a derived triply-connected boundary threshold and EVERY target cut incident
to BOTH actual target cells at EVERY stage. Bolsch target/source exhaustion with a
complete critical-avoiding q-cut network fixed at EVERY target stage.
The actual connected source seeds, marked-source exhaustion, original
source connectivity bound and exact area/connectivity limits are retained.
No properness, q-network, boundary regularity or source-Euler premise. -/
theorem forwardComponent_nonproper_q_exhaustion_both_cell_traces
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ))
    (hthree : 3 ≤ MCWDClassification.sphereConnectivity (f.forwardComponent z (n+1) : Set ℂ)) :
    let H := EremenkosConjecture.complexPlaneHomeomorph
    ∃ Ω : ℕ → Set ℂ,
      Monotone Ω ∧ (⋃ k,Ω k) = (f.forwardComponent z (n+1) : Set ℂ) ∧
      (∀ k,IsOpen (Ω k) ∧ IsConnected (Ω k) ∧ IsCompact (closure (Ω k)) ∧
        closure (Ω k) ⊆ (f.forwardComponent z (n+1) : Set ℂ) ∧
        f.representative a ∈ Ω k ∧
        let D := Ω k
        ∃ (s : Finset (Set ℂ)) (T : Finset (Set Plane)) (A : T → Set ℂ) (p q : T → ℂ),
          (∀ C ∈ s,TauCeti.IsJordanCurve C) ∧
          (∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = H '' C) ∧
          (∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D) ∧ frontier D = ⋃ C ∈ s,C ∧
          3 ≤ s.card ∧ T.card = s.card ∧ (∀ i,H '' A i = i.val) ∧
          (∀ i,A i ⊆ closure D) ∧
          (∀ i,IsPolygonal (H '' A i)) ∧
          (∀ i,IsArcBetween (H '' A i) (H (p i)) (H (q i))) ∧
          (∀ i,p i ≠ q i ∧ p i ∈ frontier D ∧ q i ∈ frontier D) ∧
          (∀ i,A i \ {p i,q i} ⊆ D) ∧
          (∀ i,A i ∩ frontier D = {p i,q i}) ∧
          Pairwise (Disjoint on A) ∧ Disjoint (frontier D ∪ ⋃ i,A i)
            (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)) ∧
          (∀ x ∈ MCWDClassification.sphereComplement D,∃ y ∈ MCWDClassification.sphereComplement (f.forwardComponent z (n+1) : Set ℂ),
            y ∈ connectedComponentIn (MCWDClassification.sphereComplement D) x) ∧
          ∃ l ∈ D \ ⋃ i,A i,∃ r ∈ D \ ⋃ i,A i,
            connectedComponentIn (D \ ⋃ i,A i) l ≠ connectedComponentIn (D \ ⋃ i,A i) r ∧
            connectedComponentIn (D \ ⋃ i,A i) '' (D \ ⋃ i,A i) =
              {connectedComponentIn (D \ ⋃ i,A i) l,connectedComponentIn (D \ ⋃ i,A i) r} ∧
            (∀ x ∈ D \ ⋃ i,A i,IsSimplyConnected (connectedComponentIn (D \ ⋃ i,A i) x)) ∧
            ∀ i,A i ⊆ frontier (connectedComponentIn (D \ ⋃ i,A i) l) ∩
              frontier (connectedComponentIn (D \ ⋃ i,A i) r)) ∧
      (∀ k,closure (Ω k) ⊆ Ω (k+1)) ∧
      let G := fun k => connectedComponentIn
        ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω k) a
      Monotone G ∧ (⋃ k,G k) = (f.forwardComponent z n : Set ℂ) ∧
      (∀ k,IsOpen (G k) ∧ IsConnected (G k) ∧ a ∈ G k ∧
        MCWDClassification.sphereConnectivity (G k) ≤
          MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ)) ∧
      (∀ K : Set ℂ,IsCompact K → K ⊆ (f.forwardComponent z n : Set ℂ) → ∃ k,K ⊆ G k) ∧
      Monotone (fun k => MCWDClassification.sphereConnectivity (Ω k)) ∧
      MCWDClassification.sphereConnectivity (f.forwardComponent z (n+1) : Set ℂ) =
        ⨆ k,MCWDClassification.sphereConnectivity (Ω k) ∧
      (3 ≤ MCWDClassification.sphereConnectivity (f.forwardComponent z (n+1) : Set ℂ) →
        ∀ᶠ k in atTop,3 ≤ MCWDClassification.sphereConnectivity (Ω k)) ∧
      ∀ p : ℂ → ℝ≥0∞,(∫⁻ w in (f.forwardComponent z n : Set ℂ),p w) =
        ⨆ k,∫⁻ w in G k,p w := by
  classical
  let U := f.forwardComponent z n
  let V := f.forwardComponent z (n+1)
  have hUc : IsConnected (U : Set ℂ) :=
    f.isConnected_fatouComponent (f.iterate_mem_fatouSet hn hz n)
  have hVc : IsConnected (V : Set ℂ) :=
    f.isConnected_fatouComponent (f.iterate_mem_fatouSet hn hz (n+1))
  have hm : MapsTo f.representative U V := fun w hw =>
    (f.forwardComponentMap hn hz n ⟨w,hw⟩).property
  have hUreg : (U : Set ℂ) ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  obtain ⟨K,hK,hKU⟩ := MCWDClassification.exists_compact_plane_covering U.isOpen
  have hseed (k : ℕ) : ∃ S : Set ℂ,IsCompact S ∧ IsConnected S ∧
      K k ∪ {a} ⊆ S ∧ S ⊆ U :=
    MCWDClassification.exists_compact_connected_plane_seed
      ((hK k).1.union isCompact_singleton) U.isOpen hUc
      (union_subset (hK k).2 (singleton_subset_iff.mpr ha))
  choose S hSk hSc hKS hSU using hseed
  obtain ⟨Ω,hΩm,hΩunion,hΩdata,hnest,_⟩ :=
    MCWDClassification.exists_complex_indexed_q_exhaustion_both_cell_traces V.isOpen hVc
      (f.forwardComponent_countable_criticalValues hn z n) hthree
      (fun k => f.representative '' S k)
      (fun k => (hSk k).image_of_continuousOn
        ((f.analyticOnNhd_regularSet.mono hUreg).continuousOn.mono (hSU k)))
      (fun k => (image_mono (hSU k)).trans hm.image_subset)
  have hSmaps (k : ℕ) : S k ⊆ (U : Set ℂ) ∩ f.representative ⁻¹' Ω k := by
    intro w hw
    exact ⟨hSU k hw,(hΩdata k).2.2.2.2.1 (mem_image_of_mem f.representative hw)⟩
  have haS (k : ℕ) : a ∈ S k := hKS k (Or.inr (mem_singleton a))
  let G := fun k => connectedComponentIn ((U : Set ℂ) ∩ f.representative ⁻¹' Ω k) a
  have hSG (k : ℕ) : S k ⊆ G k :=
    (hSc k).isPreconnected.subset_connectedComponentIn (haS k) (hSmaps k)
  have hGm : Monotone G := by
    intro k l hkl
    exact connectedComponentIn_mono a (fun _ hw => ⟨hw.1,hΩm hkl hw.2⟩)
  have hGo (k : ℕ) : IsOpen (G k) :=
    (f.forwardComponent_target_preimage_isOpen hz n (hΩdata k).1).connectedComponentIn
  have hGunion : (⋃ k,G k) = (U : Set ℂ) := by
    apply Subset.antisymm
    · intro w hw
      obtain ⟨k,hk⟩ := mem_iUnion.mp hw
      exact (connectedComponentIn_subset _ _ hk).1
    · intro w hw
      obtain ⟨k,hk⟩ := mem_iUnion.mp (hKU.symm ▸ hw)
      exact mem_iUnion.mpr ⟨k,hSG k (hKS k (Or.inl hk))⟩
  have hregs (k : ℕ) : ∀ x ∈ MCWDClassification.sphereComplement (Ω k),
      ∃ y ∈ MCWDClassification.sphereComplement (V : Set ℂ),
        y ∈ connectedComponentIn (MCWDClassification.sphereComplement (Ω k)) x := by
    obtain ⟨s,T,A,p,q,hJ,hcircle,hd,hF,_hcard3,hcard,hphys,hcl,hpoly,harc,hends,hinside,hmeet,
      hpair,havoid,hreg,hcells⟩ := (hΩdata k).2.2.2.2.2
    exact hreg
  obtain ⟨hcm,hclimit⟩ := MCWDClassification.regular_open_exhaustion_connectivity_limit
    (fun k => (hΩdata k).1) hΩm hΩunion hregs
  refine ⟨Ω,hΩm,hΩunion,?_,hnest,hGm,hGunion,?_,?_,hcm,hclimit,?_,?_⟩
  · intro k
    obtain ⟨ho,hc,hk,hV,hS,hQ⟩ := hΩdata k
    exact ⟨ho,hc,hk,hV,hS (mem_image_of_mem f.representative (haS k)),hQ⟩
  · intro k
    refine ⟨hGo k,isConnected_connectedComponentIn_iff.mpr (hSmaps k (haS k)),
      mem_connectedComponentIn (hSmaps k (haS k)),?_⟩
    exact f.forwardComponent_regular_target_preimage_connectivity_le_source hn hz n
      (hΩdata k).1 (hSmaps k (haS k)) (hregs k)
  · intro Q hQ hQU
    exact hQ.elim_directed_cover G hGo (hQU.trans hGunion.symm.subset) hGm.directed_le
  · intro hthree
    exact MCWDClassification.regular_open_exhaustion_eventually_connectivity_ge
      (fun k => (hΩdata k).1) hΩm hΩunion hregs 2 hthree
  · intro p
    change (∫⁻ w in (U : Set ℂ),p w) = ⨆ k,∫⁻ w in G k,p w
    exact (congrArg (fun A : Set ℂ => ∫⁻ w in A,p w) hGunion.symm).trans
      (setLIntegral_iUnion_of_directed p hGm.directed_le)
end WanderingDynamics.PlaneMeromorphicMap
