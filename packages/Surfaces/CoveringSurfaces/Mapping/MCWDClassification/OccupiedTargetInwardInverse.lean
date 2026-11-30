module
public import MCWDClassification.ConnectedInversePlaqueComponent
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification
/-- DERIVE a one-sided inverse neighbourhood inside the SAME marked
network-complement source piece. Target occupied-chart geometry constructs
an actual connected half-disc; the original boundary closure gives the
intersection witness. No inward-preimage/side-matching conclusion premise. -/
theorem exists_inward_inverse_neighbourhood_of_occupied_target_chart
    {f : ℂ → ℂ} {C A V W : Set ℂ} {x p : ℂ}
    (hC : IsOpen C) (hpC : p ∈ C)
    (hpcl : p ∈ closure (connectedComponentIn (C \ (closure C ∩ f ⁻¹' A)) x))
    (hmap : MapsTo f (connectedComponentIn (C \ (closure C ∩ f ⁻¹' A)) x) V)
    (hVA : Disjoint V A)
    (q : OpenPartialHomeomorph ℂ ℂ) (hpq : p ∈ q.source) (hq : (q : ℂ → ℂ) = f)
    (e : ℂ ≃ₜ ℂ) (he0 : e (f p) = 0) (hW : IsOpen W) (hpW : f p ∈ W)
    (hside : ∀ w ∈ W,w ∈ V ↔ 0 < (e w).im) :
    ∃ O : Set ℂ,IsOpen O ∧ f p ∈ O ∧ O ⊆ q.target ∧
      ∀ w ∈ O ∩ V,q.symm w ∈ connectedComponentIn (C \ (closure C ∩ f ⁻¹' A)) x ∧
        f (q.symm w) = w := by
  let K := closure C ∩ f ⁻¹' A
  let D := connectedComponentIn (C \ K) x
  have hyq : f p ∈ q.target := by simpa only [hq] using q.map_source hpq
  have hqinv : q.symm (f p) = p := by simpa only [hq] using q.left_inv hpq
  let O₀ := (q.target ∩ q.symm ⁻¹' C) ∩ W
  have hO₀ : IsOpen O₀ := (q.symm.isOpen_inter_preimage hC).inter hW
  have hyO₀ : f p ∈ O₀ := ⟨⟨hyq,by change q.symm (f p) ∈ C;rw [hqinv];exact hpC⟩,hpW⟩
  have himageO : IsOpen (e '' O₀) := e.isOpenMap _ hO₀
  have hzeroO : (0 : ℂ) ∈ e '' O₀ := ⟨f p,hyO₀,he0⟩
  obtain ⟨r,hr,hrO⟩ := Metric.isOpen_iff.mp himageO 0 hzeroO
  let O := e.symm '' ball (0 : ℂ) r
  have hO : IsOpen O := e.symm.isOpenMap _ isOpen_ball
  have hyO : f p ∈ O := by
    refine ⟨0,mem_ball_self hr,?_⟩
    rw [←he0,e.symm_apply_apply]
  have hOO₀ : O ⊆ O₀ := by
    rintro w ⟨u,hu,rfl⟩
    obtain ⟨v,hv,hvu⟩ := hrO hu
    rw [←hvu,e.symm_apply_apply]
    exact hv
  have hOT : O ⊆ q.target := fun _ hw => (hOO₀ hw).1.1
  have hset : O ∩ V = e.symm '' (ball (0 : ℂ) r ∩ {u : ℂ | 0 < u.im}) := by
    ext w
    constructor
    · rintro ⟨hwO,hwV⟩
      obtain ⟨u,hu,huw⟩ := hwO
      refine ⟨u,⟨hu,?_⟩,huw⟩
      change 0 < u.im
      have hh := (hside w (hOO₀ ⟨u,hu,huw⟩).2).mp hwV
      simpa only [←huw,e.apply_symm_apply] using hh
    · rintro ⟨u,⟨hu,huim⟩,rfl⟩
      change 0 < u.im at huim
      have hwO : e.symm u ∈ O := ⟨u,hu,rfl⟩
      refine ⟨hwO,(hside _ (hOO₀ hwO).2).mpr ?_⟩
      simpa only [e.apply_symm_apply] using huim
  have hconn : IsPreconnected (O ∩ V) := by
    rw [hset]
    exact (((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected).image
      e.symm e.symm.continuous.continuousOn
  have hinv : MapsTo q.symm (O ∩ V) (C \ K) := by
    intro w hw
    have hwT := hOT hw.1
    have hfq : f (q.symm w) = w := by simpa only [hq] using q.right_inv hwT
    refine ⟨(hOO₀ hw.1).1.2,?_⟩
    intro hpK
    exact disjoint_left.mp hVA hw.2 (hfq ▸ hpK.2)
  have hmapq : MapsTo q D V := by simpa only [hq] using hmap
  have hinside := inverse_connected_target_plaque_maps_to_marked_component q hpq hpcl hO
    (by simpa only [hq] using hyO) hOT hconn hmapq hinv
  refine ⟨O,hO,hyO,hOT,?_⟩
  intro w hw
  exact ⟨hinside hw,by simpa only [hq] using q.right_inv (hOT hw.1)⟩
end MCWDClassification
