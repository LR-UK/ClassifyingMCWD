module
public import MCWDClassification.ProperHolomorphicFiniteDiscDecompositions

@[expose] public section
open Set Function Topology Metric
noncomputable section
namespace MCWDClassification

/-- Full preimages of separately partitioned target sets assemble over
the dependent index of all their source pieces. -/
theorem full_preimage_union_of_fibre_partitions
    {X Y I : Type*} {A : I → Type*} (f : X → Y) (U : Set X)
    (W : I → Set Y) (B : (i : I) → A i → Set X)
    (hpart : ∀ i, U ∩ f ⁻¹' W i = ⋃ a, B i a) :
    U ∩ f ⁻¹' (⋃ i, W i) = ⋃ a : Sigma A, B a.1 a.2 := by
  ext x
  constructor
  · rintro ⟨hxU, hxW⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxW
    have hxB : x ∈ ⋃ a, B i a := hpart i ▸ ⟨hxU, hxi⟩
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hxB
    exact mem_iUnion.mpr ⟨⟨i, a⟩, hxa⟩
  · intro hx
    obtain ⟨⟨i, a⟩, hxa⟩ := mem_iUnion.mp hx
    have hxP : x ∈ U ∩ f ⁻¹' W i := (hpart i).symm ▸ mem_iUnion.mpr ⟨a, hxa⟩
    exact ⟨hxP.1, mem_iUnion.mpr ⟨i, hxP.2⟩⟩

/-- Disjoint target sets separate every pair of their source pieces,
while pieces over the same target set use the given fibrewise separation. -/
theorem pairwise_disjoint_preimage_pieces
    {X Y I : Type*} {A : I → Type*} (f : X → Y) (U : Set X)
    (W : I → Set Y) (B : (i : I) → A i → Set X)
    (hpart : ∀ i, U ∩ f ⁻¹' W i = ⋃ a, B i a)
    (hW : Pairwise (fun i j => Disjoint (W i) (W j)))
    (hB : ∀ i, Pairwise (fun a b => Disjoint (B i a) (B i b))) :
    Pairwise (fun (a b : Sigma A) => Disjoint (B a.1 a.2) (B b.1 b.2)) := by
  intro a b hab
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    exact hB i (by intro he; apply hab; cases he; rfl)
  · apply disjoint_left.mpr
    intro x hxa hxb
    have hxi : x ∈ U ∩ f ⁻¹' W i := (hpart i).symm ▸ mem_iUnion.mpr ⟨a, hxa⟩
    have hxj : x ∈ U ∩ f ⁻¹' W j := (hpart j).symm ▸ mem_iUnion.mpr ⟨b, hxb⟩
    exact disjoint_left.mp (hW hij) hxi.2 hxj.2

/-- Simultaneous target discs yield one actual finite disjoint family of
source discs indexed by all fibres over their centres. Full preimages of
the closed discs, their interiors and their circles use this same family.
The compact-core set identity retains the same radii and source pieces. -/
theorem proper_holomorphic_finite_source_disc_family
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hΩV : Ω ⊆ V) (s : Finset ℂ) (hsΩ : (s : Set ℂ) ⊆ Ω) :
    let J := Σ y : ↥(s : Set ℂ), ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)})
    Finite J ∧ ∃ (r : ↥(s : Set ℂ) → ℝ) (O : J → Set ℂ),
      (∀ y : ↥(s : Set ℂ), 0 < r y) ∧
      (∀ y : ↥(s : Set ℂ), closedBall (y : ℂ) (r y) ⊆ Ω) ∧
      Pairwise (fun (y w : ↥(s : Set ℂ)) =>
        Disjoint (closedBall (y : ℂ) (r y)) (closedBall (w : ℂ) (r w))) ∧
      (∀ a : J, IsOpen (O a) ∧ IsConnected (O a) ∧ (a.2 : ℂ) ∈ O a ∧
        closure (O a) ⊆ (U : Set ℂ) ∩ f ⁻¹' Ω ∧
        IsClosedTopologicalDisc (closure (O a)) ∧ interior (closure (O a)) = O a ∧
        TauCeti.IsJordanCurve (frontier (O a))) ∧
      Pairwise (fun (a b : J) => Disjoint (closure (O a)) (closure (O b))) ∧
      (U : Set ℂ) ∩ f ⁻¹' (⋃ y : ↥(s : Set ℂ), closedBall (y : ℂ) (r y)) =
        ⋃ a : J, closure (O a) ∧
      (U : Set ℂ) ∩ f ⁻¹' (⋃ y : ↥(s : Set ℂ), ball (y : ℂ) (r y)) = ⋃ a : J, O a ∧
      (U : Set ℂ) ∩ f ⁻¹' (⋃ y : ↥(s : Set ℂ), sphere (y : ℂ) (r y)) =
        ⋃ a : J, frontier (O a) ∧
      ∀ K : Set ℂ,
        (U : Set ℂ) ∩ f ⁻¹' (K \ ⋃ y : ↥(s : Set ℂ), ball (y : ℂ) (r y)) =
          ((U : Set ℂ) ∩ f ⁻¹' K) \ ⋃ a : J, O a := by
  classical
  let I := ↥(s : Set ℂ)
  let J := Σ y : I, ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)})
  let : ∀ y : I, Finite ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)}) := fun y =>
    (plane_fibre_finite_of_proper_open U V hm hf hp ho
      (⟨y, hΩV (hsΩ y.property)⟩ : V)).to_subtype
  have hJfinite : Finite J := inferInstance
  obtain ⟨r, hr, hrΩ, htD, hdec⟩ := proper_holomorphic_finite_disc_decompositions
    U V hm hf hp ho Ω hΩ hΩV s hsΩ
  choose P hP hPD hD hB hF using hdec
  let O : J → Set ℂ := fun a => P a.1 a.2
  have hpart (a : J) : closure (O a) ⊆
      (U : Set ℂ) ∩ f ⁻¹' closedBall (a.1 : ℂ) (r a.1) := by
    intro z hz
    exact (hD a.1).symm ▸ mem_iUnion.mpr ⟨a.2, hz⟩
  have hOD : Pairwise (fun (a b : J) => Disjoint (closure (O a)) (closure (O b))) :=
    pairwise_disjoint_preimage_pieces f (U : Set ℂ)
      (fun y : I => closedBall (y : ℂ) (r y)) (fun y a => closure (P y a)) hD htD hPD
  have hClosed := full_preimage_union_of_fibre_partitions f (U : Set ℂ)
    (fun y : I => closedBall (y : ℂ) (r y)) (fun y a => closure (P y a)) hD
  have hOpen := full_preimage_union_of_fibre_partitions f (U : Set ℂ)
    (fun y : I => ball (y : ℂ) (r y)) P hB
  have hFront := full_preimage_union_of_fibre_partitions f (U : Set ℂ)
    (fun y : I => sphere (y : ℂ) (r y)) (fun y a => frontier (P y a)) hF
  refine ⟨hJfinite, r, O, hr, hrΩ, htD, ?_, hOD, hClosed, hOpen, hFront, ?_⟩
  · intro a
    obtain ⟨hPo, hPc, hcentre, hPU, hDisc, hreg, hJF⟩ := hP a.1 a.2
    refine ⟨hPo, hPc, hcentre, ?_, hDisc, hreg, hJF⟩
    intro z hz
    have hzPart := hpart a hz
    exact ⟨hzPart.1, hrΩ a.1 hzPart.2⟩
  · intro K
    rw [← hOpen]
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_sdiff]
    tauto

end MCWDClassification