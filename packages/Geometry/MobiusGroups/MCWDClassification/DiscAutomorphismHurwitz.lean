module
public import MCWDClassification.DiscAutomorphismActionCompactness
public import MCWDClassification.DiscAutomorphismUniform
public import BoundedWanderingDomains.NormalFamilies

@[expose] public section
open Set Function Filter Metric Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Automorphism convergence gives locally uniform convergence of the
plane readings, as required by the Hurwitz step in Proposition 3.4. -/
theorem discAut_plane_tendstoLocallyUniformly
    (e : ℕ → DiscAut) (g : DiscAut) (h : Tendsto e atTop (𝓝 g)) :
    TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => ((e n).val u : ℂ)))
      (planeExtension (fun u => (g.val u : ℂ))) atTop (ball (0 : ℂ) 1) := by
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  rw [Metric.tendstoUniformlyOn_iff]
  have hu := Metric.tendstoUniformly_iff.mp (discAut_tendstoUniformly h)
  intro ε hε
  filter_upwards [hu ε hε] with n hn
  intro z hz
  rw [show planeExtension (fun u => (g.val u : ℂ)) z = (g.val ⟨z, hz⟩ : ℂ) from
    planeExtension_coe _ ⟨z, hz⟩,
    show planeExtension (fun u => ((e n).val u : ℂ)) z = ((e n).val ⟨z, hz⟩ : ℂ) from
    planeExtension_coe _ ⟨z, hz⟩]
  exact hn ⟨z, hz⟩

/-- Hurwitz's theorem in the author's Proposition 3.4 argument:
a convergent sequence of fixed-point-free disc automorphisms can only
have a limit fixing an interior point if that limit is the identity. -/
theorem discAut_limit_eq_one_of_fixed_point
    (e : ℕ → DiscAut) (g : DiscAut) (h : Tendsto e atTop (𝓝 g))
    (hfree : ∀ n a, (e n).val a ≠ a) (a : unitDisc) (ha : g.val a = a) :
    g = 1 := by
  let f (n : ℕ) := planeExtension (fun u => ((e n).val u : ℂ))
  let G := planeExtension (fun u => (g.val u : ℂ))
  have hd (n : ℕ) : DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (e n).property.1)
  have hid : TendstoUniformlyOn (fun (_ : ℕ) (z : ℂ) => z) id atTop (ball (0 : ℂ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall (fun _ z _ => by simpa using hε)
  have hl : TendstoLocallyUniformlyOn (fun n z => f n z - z) (fun z => G z - z)
      atTop (ball (0 : ℂ) 1) :=
    (discAut_plane_tendstoLocallyUniformly e g h).fun_sub
      hid.tendstoLocallyUniformlyOn
  have hn : ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) 1, f n z - z ≠ 0 := by
    filter_upwards [] with n z hz
    apply sub_ne_zero.mpr
    intro he
    apply hfree n ⟨z, hz⟩
    apply Subtype.ext
    exact (planeExtension_coe (fun u => ((e n).val u : ℂ)) ⟨z, hz⟩).symm.trans he
  have hh := Complex.eqOn_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn
    isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hn
    (Eventually.of_forall (fun n => (hd n).sub differentiableOn_id)) hl
  rcases hh with hz | hz
  · apply Subtype.ext
    apply Homeomorph.ext
    intro b
    apply Subtype.ext
    change (g.val b : ℂ) = (b : ℂ)
    have hb := sub_eq_zero.mp (hz b.property)
    simpa only [G, planeExtension_coe] using hb
  · exfalso
    apply hz (a : ℂ) a.property
    rw [show G a = (g.val a : ℂ) from planeExtension_coe _ a, ha, sub_self]

end MCWDClassification
