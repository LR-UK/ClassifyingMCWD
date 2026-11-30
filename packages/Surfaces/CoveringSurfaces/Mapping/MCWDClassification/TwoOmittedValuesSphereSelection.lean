module
public import MCWDClassification.Prop52CompactTargetSelection
public import MCWDClassification.Prop52OpenDomainSphericalHurwitz
public import FunctionTheory.NormalFamilies.ZalcmanMontel
@[expose] public section
noncomputable section
open Set Filter Metric Function OnePoint
open scoped Topology
namespace MCWDClassification
open NoWanderingDomains FunctionTheory

/-- The exact Montel/Hurwitz extraction used in Taylor28.2. On ANY actual
connected open domain, a holomorphic sequence omitting two fixed finite
values has a continuous spherical subsequential limit which is everywhere
finite OR identically infinity. Both alternatives are derived. -/
theorem exists_spherical_subsequence_two_omitted_values
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (f : ℕ → ℂ → ℂ) (hf : ∀ n,DifferentiableOn ℂ (f n) U)
    {a b : ℂ} (hab : a ≠ b)
    (ha : ∀ n z,z ∈ U → f n z ≠ a) (hb : ∀ n z,z ∈ U → f n z ≠ b) :
    ∃ (φ : ℕ → ℕ) (g : C(U,ℂ̂)),StrictMono φ ∧
      TendstoLocallyUniformly (fun n (z : U) => ((f (φ n) z : ℂ) : ℂ̂)) g atTop ∧
      ((∀ z,g z ≠ ∞) ∨ (∀ z,g z = ∞)) := by
  classical
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let F : ℕ → C(U,ℂ̂) := fun n => ⟨fun z => ((f n z : ℂ) : ℂ̂),
    OnePoint.continuous_coe.comp ((hf n).continuousOn.comp_continuous
      continuous_subtype_val (fun z => z.2))⟩
  have hN (z : U) : IsNormalAt (range (fun n => (F n : U → ℂ̂))) z := by
    have hh : IsNormalAt (range (fun n w => ((f n w : ℂ) : ℂ̂))) (z : ℂ) := by
      apply isNormalAt_of_two_omitted_values hab hU
      · rintro _ ⟨n,rfl⟩
        exact (hf n).sphereHolomorphicOn hU
      · rintro _ ⟨n,rfl⟩ w hw
        exact ⟨fun h => ha n w hw (OnePoint.coe_injective h),
          fun h => hb n w hw (OnePoint.coe_injective h),OnePoint.coe_ne_infty _⟩
      · exact z.2
    exact isNormalAt_range_comp continuous_subtype_val hh
  obtain ⟨φ,g,hφ,hconv⟩ := exists_locallyUniform_subsequence_of_local_normality (F := F) hN
  let G : ℂ → ℂ̂ := fun z => if hz : z ∈ U then g ⟨z,hz⟩ else ((0 : ℂ) : ℂ̂)
  have hGz (z : U) : G z = g z := by simp only [G,dite_eq_left z.2]
  have hGeq : G ∘ (Subtype.val : U → ℂ) = g := funext hGz
  have hGc : ContinuousOn G U := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (G ∘ (Subtype.val : U → ℂ))
    rw [hGeq]
    exact g.continuous
  have hFG : TendstoLocallyUniformlyOn (fun n z => ((f (φ n) z : ℂ) : ℂ̂)) G atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe,hGeq]
    exact hconv
  have hh := prop52_spherical_hurwitz_infty_on_open hU hUc hGc hFG
    (.of_forall fun n => (hf (φ n)).sphereHolomorphicOn hU)
    (fun _ _ _ => .of_forall fun _ _ _ => OnePoint.coe_ne_infty _)
  refine ⟨φ,g,hφ,hconv,?_⟩
  rcases hh with hfin | hinf
  · exact Or.inl (fun z => by rw [←hGz]; exact hfin z z.2)
  · exact Or.inr (fun z => by rw [←hGz]; exact hinf z z.2)

end MCWDClassification
