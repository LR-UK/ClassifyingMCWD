module
public import MCWDClassification.PhysicalCircleGapExactClosedJoin
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
open scoped ENNReal
namespace MCWDClassification

/-- The open image of an injective path is its closed carrier with just
its two original endpoints removed. -/
theorem injective_path_open_image_eq_range_sdiff_endpoints
    {X : Type*} [TopologicalSpace X] {x y : X} (q : Path x y) (hq : Injective q) :
    q '' Ioo (0 : unitInterval) 1 = range q \ {x,y} := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨mem_range_self t,?_⟩
    intro hz
    rcases (show q t=x ∨ q t=y by simpa only [mem_insert_iff,mem_singleton_iff] using hz) with h | h
    · exact ht.1.ne' (hq (h.trans q.source.symm))
    · exact ht.2.ne (hq (h.trans q.target.symm))
  · rintro ⟨⟨t,rfl⟩,ht⟩
    have h0 : t ≠ 0 := fun h => ht (by simp [h])
    have h1 : t ≠ 1 := fun h => ht (by simp [h])
    exact ⟨t,⟨lt_of_le_of_ne t.property.1 h0.symm,lt_of_le_of_ne t.property.2 h1⟩,rfl⟩

/-- An actual circular gap misses every labelled exit when its endpoints
are consecutive in the finite geometric cyclic order. -/
theorem physical_sector_gap_disjoint_exits {ι : Type*} (ξ : ι → ℂ) (p : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) (hξ : ∀ i,ξ i ∈ sphere p ρ) {ij : ι × ι}
    (hp : Plane.IsSectorPair (range (fun i => physicalCircleExitDirection p (ξ i)))
      (physicalCircleExitDirection p (ξ ij.1)) (physicalCircleExitDirection p (ξ ij.2))) :
    Disjoint {z : ℂ | z ∈ sphere p ρ ∧ Complex.orthonormalBasisOneI.repr (z-p) ∈
      Plane.arcCCW (physicalCircleExitDirection p (ξ ij.1)) (physicalCircleExitDirection p (ξ ij.2))}
      (range ξ) := by
  apply Set.disjoint_left.mpr
  rintro z hz ⟨i,rfl⟩
  have hn : Complex.orthonormalBasisOneI.repr (ξ i-p) ≠ 0 := by
    intro h
    have hh := congrArg norm h
    have hh' : ‖ξ i-p‖ = ρ := by simpa only [mem_sphere,dist_eq_norm] using hξ i
    rw [LinearIsometryEquiv.norm_map,norm_zero,hh'] at hh
    exact hρ.ne' hh
  exact hp.2.2.2 _ (mem_range_self i) ((Plane.dir_mem_arcCCW_iff hn).mpr hz.2)

/-- A finite family of ACTUAL circle exits supplies the complete finite
family of closed gap joins. Their open carriers are exactly the cyclic
gaps, hence disjoint; every free circle point belongs to exactly one.
The original endpoints and one-turn spherical budget are retained. -/
theorem finite_physical_circle_exact_gap_joins {ι : Type*} [Fintype ι]
    (ξ : ι → ℂ) (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hξ : ∀ i,ξ i ∈ sphere p ρ) (hinj : Injective ξ) (h2 : ∃ i j : ι,i ≠ j) :
    let P := {ij : ι × ι | Plane.IsSectorPair
      (range (fun i => physicalCircleExitDirection p (ξ i)))
      (physicalCircleExitDirection p (ξ ij.1)) (physicalCircleExitDirection p (ξ ij.2))}
    let G := fun ij : ι × ι => {z : ℂ | z ∈ sphere p ρ ∧
      Complex.orthonormalBasisOneI.repr (z-p) ∈ Plane.arcCCW
        (physicalCircleExitDirection p (ξ ij.1)) (physicalCircleExitDirection p (ξ ij.2))}
    ∃ q : ∀ ij : P,Path (ξ ij.val.1) (ξ ij.val.2),
      (∀ ij,Injective (q ij) ∧ range (q ij) = G ij ∪ {ξ ij.val.1,ξ ij.val.2} ∧
        closure (G ij) = range (q ij) ∧ q ij '' Ioo (0 : unitInterval) 1 = G ij ∧
        eVariationOn (fun t => NoWanderingDomains.stereoEmbed (q ij t : OnePoint ℂ)) univ ≤
          ENNReal.ofReal (4*Real.pi*ρ)) ∧
      (Pairwise fun i j : P => Disjoint (q i '' Ioo (0 : unitInterval) 1) (q j '' Ioo (0 : unitInterval) 1)) ∧
      (∀ i j : P,i ≠ j → range (q i) ∩ range (q j) ⊆ range ξ) ∧
      (∀ z ∈ sphere p ρ,z ∉ range ξ ↔ ∃! ij : P,z ∈ q ij '' Ioo (0 : unitInterval) 1) := by
  classical
  let P := {ij : ι × ι | Plane.IsSectorPair
    (range (fun i => physicalCircleExitDirection p (ξ i)))
    (physicalCircleExitDirection p (ξ ij.1)) (physicalCircleExitDirection p (ξ ij.2))}
  let G := fun ij : ι × ι => {z : ℂ | z ∈ sphere p ρ ∧
    Complex.orthonormalBasisOneI.repr (z-p) ∈ Plane.arcCCW
      (physicalCircleExitDirection p (ξ ij.1)) (physicalCircleExitDirection p (ξ ij.2))}
  have hex (ij : P) := physical_circle_gap_exact_closed_join p hρ
    (hinj.ne (fun h => ij.property.2.2.1 (congrArg (fun i => physicalCircleExitDirection p (ξ i)) h)))
    (hξ ij.val.1) (hξ ij.val.2)
  choose q hq using hex
  have hopen (ij : P) : q ij '' Ioo (0 : unitInterval) 1 = G ij := by
    rw [injective_path_open_image_eq_range_sdiff_endpoints _ (hq ij).1,(hq ij).2.1]
    have hd := physical_sector_gap_disjoint_exits ξ p hρ hξ ij.property
    ext z
    simp only [mem_sdiff,mem_union,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨h,hn⟩
      exact h.resolve_right hn
    · intro hz
      exact ⟨Or.inl hz,fun hh => hh.elim
        (fun h => Set.disjoint_left.mp hd hz ⟨ij.val.1,h.symm⟩)
        (fun h => Set.disjoint_left.mp hd hz ⟨ij.val.2,h.symm⟩)⟩
  have hdisj : Pairwise fun i j : P => Disjoint (G i) (G j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    obtain ⟨h1,h2⟩ := Plane.IsSectorPair.unique
      (fun v hv => by
        obtain ⟨k,rfl⟩ := hv
        apply Plane.isDirection_dir
        intro hh
        have hn := congrArg norm hh
        have hk : ‖ξ k-p‖ = ρ := by simpa only [mem_sphere,dist_eq_norm] using hξ k
        rw [LinearIsometryEquiv.norm_map,norm_zero,hk] at hn
        exact hρ.ne' hn) i.property j.property hi.2 hj.2
    apply hij
    apply Subtype.ext
    apply Prod.ext
    · exact hinj (physicalCircleExitDirection_injOn_sphere p hρ (hξ _) (hξ _) h1)
    · exact hinj (physicalCircleExitDirection_injOn_sphere p hρ (hξ _) (hξ _) h2)
  refine ⟨q,fun ij => ⟨(hq ij).1,(hq ij).2.1,(hq ij).2.2.1,hopen ij,(hq ij).2.2.2⟩,?_,?_,?_⟩
  · intro i j hij
    rw [hopen i,hopen j]
    exact hdisj hij
  · intro i j hij z hz
    rw [(hq i).2.1,(hq j).2.1] at hz
    rcases hz.1 with hi | hi
    · rcases hz.2 with hj | hj
      · exact False.elim (Set.disjoint_left.mp (hdisj hij) hi hj)
      · rcases (show z=ξ j.val.1 ∨ z=ξ j.val.2 by simpa only [mem_insert_iff,mem_singleton_iff] using hj) with h | h
        · exact ⟨_,h.symm⟩
        · exact ⟨_,h.symm⟩
    · rcases (show z=ξ i.val.1 ∨ z=ξ i.val.2 by simpa only [mem_insert_iff,mem_singleton_iff] using hi) with h | h
      · exact ⟨_,h.symm⟩
      · exact ⟨_,h.symm⟩
  · intro z hz
    constructor
    · intro hfree
      obtain ⟨ij,hij,huniq⟩ := finite_sphere_exits_unique_cyclic_gap ξ p hρ hξ hinj h2 hz hfree
      refine ⟨⟨ij,hij.1⟩,?_,?_⟩
      · change z ∈ q ⟨ij,hij.1⟩ '' Ioo (0 : unitInterval) 1
        rw [hopen]
        exact ⟨hz,hij.2⟩
      · intro k hk
        rw [hopen] at hk
        exact Subtype.ext (huniq k ⟨k.property,hk.2⟩)
    · rintro ⟨ij,hij,_⟩
      rw [hopen] at hij
      exact fun h => Set.disjoint_left.mp (physical_sector_gap_disjoint_exits ξ p hρ hξ ij.property) hij h
end MCWDClassification

