module
public import BoundedWanderingDomains.Surfaces.HolomorphicLifting
public import BoundedWanderingDomains.Surfaces.SubtypeHolomorphic
public import BoundedWanderingDomains.Surfaces.PlaneReading
public import Mathlib.Topology.Connected.LocallyConnected

/-! Based inverse covering maps for the actual maximal-round component.
Only B is assumed simply connected (proved separately from its convexity).
The two inverse identities and simple connectedness of T are conclusions. -/
@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A global normalized exponential lift and a universal exponential
preimage determine inverse holomorphic maps on the SAME based component.
Covering lift uniqueness proves both inverse identities. -/
theorem exists_based_cover_component_homeomorph
    (Q U V W T B : TopologicalSpace.Opens ℂ)
    (p : U → V) (hp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) (hpc : IsCoveringMap p)
    (E : ℂ → Q) (hE : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E) (hEc : IsCoveringMap E)
    (r φ : ℂ → ℂ) (hpr : ∀ x : U, (p x : ℂ) = r x)
    (hU0 : (0 : ℂ) ∈ U) (hr0 : r 0 = 1) (hE0 : (E 0 : ℂ) = 1)
    (hW1 : (1 : ℂ) ∈ W) (hWV : (W : Set ℂ) ⊆ V)
    (hT : (T : Set ℂ) = connectedComponentIn ((U : Set ℂ) ∩ r ⁻¹' W) 0)
    (hB : (B : Set ℂ) = (fun ζ => (E ζ : ℂ)) ⁻¹' W)
    [SimplyConnectedSpace B]
    (hφ : DifferentiableOn ℂ φ U) (hφ0 : φ 0 = 0)
    (hfac : ∀ ζ ∈ U, (E (φ ζ) : ℂ) = r ζ) :
    ∃ e : T ≃ₜ B,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm ∧
      (∀ x : T, (e x : ℂ) = φ x) ∧
      (∀ y : B, r (e.symm y) = (E y : ℂ)) ∧ SimplyConnectedSpace T := by
  let : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace ℂ B
  have hTmem (x : ℂ) : x ∈ T ↔ x ∈ connectedComponentIn ((U : Set ℂ) ∩ r ⁻¹' W) 0 := by
    change x ∈ (T : Set ℂ) ↔ _
    rw [hT]
  have hBmem (x : ℂ) : x ∈ B ↔ (E x : ℂ) ∈ W := by
    change x ∈ (B : Set ℂ) ↔ _
    rw [hB]
    rfl
  have h0S : (0 : ℂ) ∈ (U : Set ℂ) ∩ r ⁻¹' W := ⟨hU0,by change r 0 ∈ W; simpa only [hr0] using hW1⟩
  have hT0 : (0 : ℂ) ∈ T := (hTmem 0).mpr (mem_connectedComponentIn h0S)
  have hB0 : (0 : ℂ) ∈ B := (hBmem 0).mpr (by simpa only [hE0] using hW1)
  have hTU : (T : Set ℂ) ⊆ U := by
    rw [hT]
    exact fun _ h => (connectedComponentIn_subset _ _ h).1
  have hTr : ∀ x ∈ T, r x ∈ W := fun x hx =>
    (connectedComponentIn_subset _ _ ((hTmem x).mp hx)).2
  let g : B → V := fun x => ⟨E x,hWV ((hBmem x).mp x.2)⟩
  have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    apply (mdifferentiable_subtypeVal_comp_iff V g).mp
    exact (mdifferentiable_subtype_val Q).comp (hE.comp (mdifferentiable_subtype_val B))
  let b0 : B := ⟨0,hB0⟩
  let u0 : U := ⟨0,hU0⟩
  have hbase : p u0 = g b0 := by
    apply Subtype.ext
    rw [hpr]
    exact hr0.trans hE0.symm
  obtain ⟨ψ,hψ0,hψfac,hψ⟩ := exists_holomorphic_lift hp hpc hg b0 u0 hbase
  have hψr (x : B) : r (ψ x) = (E x : ℂ) := by
    rw [← hpr]
    exact congrArg Subtype.val (congrFun hψfac x)
  have hψcont : Continuous (fun x : B => (ψ x : ℂ)) := continuous_subtype_val.comp hψ.continuous
  have hψT : ∀ x : B, (ψ x : ℂ) ∈ T := by
    have himg : (fun x : B => (ψ x : ℂ)) '' (univ : Set B) ⊆
        connectedComponentIn ((U : Set ℂ) ∩ r ⁻¹' W) 0 := by
      apply (isPreconnected_univ.image _ hψcont.continuousOn).subset_connectedComponentIn
      · exact ⟨b0,mem_univ _,by change (ψ b0 : ℂ) = 0; rw [hψ0]⟩
      · rintro ζ ⟨x,_,rfl⟩
        refine ⟨(ψ x).2,?_⟩
        change r (ψ x) ∈ W
        rw [hψr]
        exact (hBmem x).mp x.2
    intro x
    exact (hTmem _).mpr (himg (mem_image_of_mem _ (mem_univ x)))
  let Φ : T → B := fun x => ⟨φ x,by
    apply (hBmem _).mpr
    rw [hfac _ (hTU x.2)]
    exact hTr x x.2⟩
  let Ψ : B → T := fun x => ⟨ψ x,hψT x⟩
  have hΦ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Φ := by
    apply (mdifferentiable_subtypeVal_comp_iff B Φ).mp
    intro x
    exact ((hφ.differentiableAt (U.isOpen.mem_nhds (hTU x.2))).mdifferentiableAt).comp x
      (mdifferentiable_subtype_val T x)
  have hΨ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Ψ := by
    apply (mdifferentiable_subtypeVal_comp_iff T Ψ).mp
    exact (mdifferentiable_subtype_val U).comp hψ
  have hTpre : PreconnectedSpace T := by
    apply isPreconnected_iff_preconnectedSpace.mp
    rw [hT]
    exact isPreconnected_connectedComponentIn
  let : PreconnectedSpace T := hTpre
  have hΦΨ : Φ ∘ Ψ = id := by
    have heq : (fun x : B => φ (ψ x)) = fun x : B => (x : ℂ) := by
      apply hEc.eq_of_comp_eq (continuous_subtype_val.comp (hΦ.continuous.comp hΨ.continuous))
        continuous_subtype_val ?_ b0 ?_
      · funext x
        apply Subtype.ext
        exact (hfac _ (ψ x).2).trans (hψr x)
      · change φ (ψ b0 : ℂ) = (b0 : ℂ)
        rw [hψ0]
        exact hφ0
    funext x
    exact Subtype.ext (congrFun heq x)
  have hΨΦ : Ψ ∘ Φ = id := by
    let i : T → U := fun x => ⟨x,hTU x.2⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    have heq : (fun x : T => ψ (Φ x)) = i := by
      apply hpc.eq_of_comp_eq (hψ.continuous.comp hΦ.continuous) hi ?_ ⟨0,hT0⟩ ?_
      · funext x
        apply Subtype.ext
        have hpψ := congrArg Subtype.val (congrFun hψfac (Φ x))
        change (p (ψ (Φ x)) : ℂ) = (p (i x) : ℂ)
        exact hpψ.trans ((hfac _ (hTU x.2)).trans (hpr (i x)).symm)
      · have hΦ0 : Φ ⟨0,hT0⟩ = b0 := by apply Subtype.ext; exact hφ0
        dsimp only [Function.comp_apply]
        rw [hΦ0,hψ0]
    funext x
    apply Subtype.ext
    change (ψ (Φ x) : ℂ) = (x : ℂ)
    exact congrArg (fun y : U => (y : ℂ)) (congrFun heq x)
  let e : T ≃ₜ B :=
    { toFun := Φ,invFun := Ψ,
      left_inv := fun x => congrFun hΨΦ x,
      right_inv := fun x => congrFun hΦΨ x,
      continuous_toFun := hΦ.continuous,continuous_invFun := hΨ.continuous }
  exact ⟨e,hΦ,hΨ,(fun _ => rfl),hψr,e.toHomotopyEquiv.simplyConnectedSpace⟩

end MCWDClassification



