module
public import MCWDClassification.CompactRealChartJordanFamily
@[expose] public section
noncomputable section
open Set
namespace MCWDClassification
/-- Transport actual subtype real charts along an ambient homeomorphism. -/
theorem real_charts_image_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (E : X ≃ₜ Y) (K : Set X)
    (hcharts : ∀ x : K, ∃ e : OpenPartialHomeomorph K ℝ, x ∈ e.source) :
    ∀ y : E '' K, ∃ e : OpenPartialHomeomorph (E '' K) ℝ, y ∈ e.source := by
  intro y
  let H := E.image K
  obtain ⟨e,he⟩ := hcharts (H.symm y)
  refine ⟨H.symm.toOpenPartialHomeomorph.trans e,?_⟩
  exact ⟨mem_univ _,he⟩

/-- The complex-plane interface: no finite graph, Jordan decomposition or
subdivision is assumed. The actual finite disjoint family covers exactly K. -/
theorem exists_complex_disjoint_jordan_family_of_compact_real_charts
    (K : Set ℂ) (hK : IsCompact K)
    (hcharts : ∀ x : K, ∃ e : OpenPartialHomeomorph K ℝ, x ∈ e.source) :
    ∃ J : Finset (Set ℂ), (⋃ C ∈ J, C) = K ∧
      (∀ C ∈ J, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D) := by
  classical
  let E := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨J,hcover,hJordan,hdis⟩ := exists_disjoint_jordan_family_of_compact_real_charts
    (E '' K) (hK.image E.continuous) (real_charts_image_homeomorph E K hcharts)
  let J' := J.image (fun C => E.symm '' C)
  refine ⟨J',?_,?_,?_⟩
  · have hunion : (⋃ C ∈ J', C) = E.symm '' (⋃ C ∈ J, C) := by
      ext x
      simp only [J',Finset.mem_image,mem_iUnion,exists_prop,mem_image]
      aesop
    rw [hunion,hcover]
    exact E.symm_image_image K
  · intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    exact (TauCeti.isJordanCurve_image_homeomorph_iff E.symm).mpr (hJordan D hD)
  · intro C hC D hD hne
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hD
    have hAB : A ≠ B := fun h => hne (congrArg (fun C => E.symm '' C) h)
    apply Set.disjoint_left.mpr
    rintro x ⟨a,ha,hax⟩ ⟨b,hb,hbx⟩
    have hab := E.symm.injective (hax.trans hbx.symm)
    exact Set.disjoint_left.mp (hdis A hA B hB hAB) ha (hab.symm ▸ hb)
end MCWDClassification
