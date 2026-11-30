module
public import MCWDClassification.PhysicalBoundaryBranchGerms
public import Mathlib.Data.Set.Card
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- Actual common physical branch germs and compact residual exclusion
transport the FULL named central boundary fibre bijectively to every nearby
physical edge point. No constant fibre cardinality or exhaustive-nearby-fibre
certificate is a premise. Distinct source branch labels stay distinct. -/
theorem eventually_named_physical_boundary_fibre_equiv
    {F : ℂ → ℂ} {K S : Set ℂ} {y₀ : ℂ}
    (hK : IsCompact K) (hF : ContinuousOn F K)
    (hB : (K ∩ F ⁻¹' {y₀}).Finite)
    (q : ↥(K ∩ F ⁻¹' {y₀}) → OpenPartialHomeomorph ℂ ℂ)
    (hq : ∀ p, (q p : ℂ → ℂ) = F)
    (hpq : ∀ p : ↥(K ∩ F ⁻¹' {y₀}),p.val ∈ (q p).source)
    (hpair : Pairwise (fun p j => Disjoint (q p).source (q j).source))
    (hgerm : ∀ p,∀ᶠ w in 𝓝 y₀,w ∈ F '' (K ∩ (q p).source) ↔ w ∈ S) :
    ∀ᶠ w in 𝓝 y₀,w ∈ S → Nonempty (↥(K ∩ F ⁻¹' {y₀}) ≃ {p : ℂ // p ∈ K ∧ F p = w}) := by
  classical
  let B := K ∩ F ⁻¹' {y₀}
  let := hB.fintype
  let U := ⋃ p : B,(q p).source
  have hU : IsOpen U := isOpen_iUnion (fun p => (q p).open_source)
  have hbad : IsCompact (F '' (K \ U)) :=
    (hK.diff hU).image_of_continuousOn (hF.mono sdiff_subset)
  have hybad : y₀ ∉ F '' (K \ U) := by
    rintro ⟨p,hp,hpy⟩
    exact hp.2 (mem_iUnion.mpr ⟨⟨p,hp.1,hpy⟩,hpq ⟨p,hp.1,hpy⟩⟩)
  have hgs : ∀ᶠ w in 𝓝 y₀,∀ p : B,w ∈ F '' (K ∩ (q p).source) ↔ w ∈ S :=
    Filter.eventually_all.mpr hgerm
  filter_upwards [hbad.isClosed.isOpen_compl.mem_nhds hybad,hgs] with w hwbad hwgs hwS
  let pick (p : B) : ℂ := ((hwgs p).mpr hwS).choose
  have hpick (p : B) : pick p ∈ K ∩ (q p).source ∧ F (pick p) = w :=
    ((hwgs p).mpr hwS).choose_spec
  let η : B → {p ∈ K | F p = w} := fun p => ⟨pick p,(hpick p).1.1,(hpick p).2⟩
  have hηi : Injective η := by
    intro p j h
    by_contra hne
    have hval : pick p = pick j := congrArg Subtype.val h
    exact disjoint_left.mp (hpair hne) (hpick p).1.2 (hval.symm ▸ (hpick j).1.2)
  have hηs : Surjective η := by
    intro p
    have hpU : p.val ∈ U := by
      by_contra h
      exact hwbad ⟨p.val,⟨p.property.1,h⟩,p.property.2⟩
    obtain ⟨j,hpj⟩ := mem_iUnion.mp hpU
    refine ⟨j,Subtype.ext ?_⟩
    apply (q j).injOn (hpick j).1.2 hpj
    rw [hq j,(hpick j).2,p.property.2]
  exact ⟨Equiv.ofBijective η ⟨hηi,hηs⟩⟩

/-- The preceding constructed bijection preserves the true extended FULL
source-fibre cardinality on a whole physical edge germ. -/
theorem eventually_physical_boundary_fibre_encard_eq
    {F : ℂ → ℂ} {K S : Set ℂ} {y₀ : ℂ}
    (hK : IsCompact K) (hF : ContinuousOn F K)
    (hB : (K ∩ F ⁻¹' {y₀}).Finite)
    (q : ↥(K ∩ F ⁻¹' {y₀}) → OpenPartialHomeomorph ℂ ℂ)
    (hq : ∀ p, (q p : ℂ → ℂ) = F)
    (hpq : ∀ p : ↥(K ∩ F ⁻¹' {y₀}),p.val ∈ (q p).source)
    (hpair : Pairwise (fun p j => Disjoint (q p).source (q j).source))
    (hgerm : ∀ p,∀ᶠ w in 𝓝 y₀,w ∈ F '' (K ∩ (q p).source) ↔ w ∈ S) :
    ∀ᶠ w in 𝓝 y₀,w ∈ S → {p ∈ K | F p = w}.encard = (K ∩ F ⁻¹' {y₀}).encard := by
  filter_upwards [eventually_named_physical_boundary_fibre_equiv hK hF hB q hq hpq hpair hgerm]
    with w hw hwS
  obtain ⟨e⟩ := hw hwS
  exact (Set.encard_congr e).symm

end MCWDClassification
