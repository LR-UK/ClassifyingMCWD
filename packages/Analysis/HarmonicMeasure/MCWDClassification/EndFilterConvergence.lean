module
public import MCWDClassification.CoverBoundedDistanceEndConvergence

@[expose] public section
open Set Metric Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification.SurfaceEnd

/-- Approach to an end along an arbitrary filter, expressed directly by
its compact-complement components, without a topology on the set of ends. -/
def TendsToEndAlong {A X : Type*} [TopologicalSpace X]
    (γ : A → X) (l : Filter A) (e : SurfaceEnd X) : Prop :=
  ∀ K hK, ∀ᶠ a in l, γ a ∈ e.region K hK

theorem TendsToEndAlong.comp
    {A B X : Type*} [TopologicalSpace X] {γ : A → X}
    {l : Filter A} {m : Filter B} {e : SurfaceEnd X}
    (hγ : TendsToEndAlong γ l e) {g : B → A} (hg : Tendsto g m l) :
    TendsToEndAlong (γ ∘ g) m e := by
  intro K hK
  exact hg.eventually (hγ K hK)

theorem tendsToEndAlong_atTop_iff
    {X : Type*} [TopologicalSpace X] (γ : ℝ → X) (e : SurfaceEnd X) :
    TendsToEndAlong γ atTop e ↔ TendsToEnd γ e := Iff.rfl

/-- Filter version of bounded-distance transfer, including unrestricted
approach within a Stolz region. -/
theorem TendsToEndAlong.of_eventually_bounded_distance
    {A X : Type*} [MetricSpace X] [ProperSpace X]
    (hballs : ∀ x : X, ∀ r : ℝ, IsPreconnected (closedBall x r))
    {γ η : A → X} {l : Filter A} {e : SurfaceEnd X}
    (hγ : TendsToEndAlong γ l e) (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ᶠ t in l, dist (γ t) (η t) ≤ R) : TendsToEndAlong η l e := by
  intro K hK
  obtain ⟨c, _⟩ := e.region_nonempty ∅ isCompact_empty
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall c
  let L := closedBall c (r + R)
  have hL : IsCompact L := isCompact_closedBall c (r + R)
  have hKL : K ⊆ L := hr.trans (closedBall_subset_closedBall (by linarith))
  filter_upwards [hγ L hL, hbound] with t ht hdist
  have hγK : γ t ∈ e.region K hK := e.nested K L hK hL hKL ht
  have hout : r + R < dist (γ t) c := by
    have hn := e.region_subset_compl L hL ht
    exact lt_of_not_ge hn
  have havoid : closedBall (γ t) R ⊆ Kᶜ := by
    intro y hy hyK
    have hyc : dist y c ≤ r := hr hyK
    have hgy : dist (γ t) y ≤ R := by
      simpa only [mem_closedBall, dist_comm] using hy
    have htri := dist_triangle (γ t) y c
    linarith
  have hsub : closedBall (γ t) R ⊆ connectedComponentIn Kᶜ (γ t) :=
    (hballs (γ t) R).subset_connectedComponentIn (mem_closedBall_self hR) havoid
  rw [e.region_eq_component K hK hγK]
  apply hsub
  simpa only [mem_closedBall, dist_comm] using hdist


/-- The filter transfer instantiated with the surface covering metric. -/
theorem TendsToEndAlong.of_bounded_cover_distance
    {A M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    {γ η : A → M} {l : Filter A} {e : SurfaceEnd M}
    (hγ : TendsToEndAlong γ l e) (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ᶠ t in l, coverDistance p (γ t) (η t) ≤ R) :
    TendsToEndAlong η l e := by
  let := coverMetricSpace p
  let : ProperSpace M := coverMetricSpace_proper p
  have hballs : ∀ x : M, ∀ r : ℝ, IsPreconnected (closedBall x r) := by
    intro x r
    change IsPreconnected {y | coverDistance p y x ≤ r}
    simpa only [coverDistance_comm p] using coverClosedBall_isPreconnected p x r
  exact hγ.of_eventually_bounded_distance hballs R hR hbound

end MCWDClassification.SurfaceEnd
