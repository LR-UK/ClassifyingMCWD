module
public import MCWDClassification.Prop52NormalizedPlaneData
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- All centred circles wholly contained in the actual plane domain. The
based component through1 will give its actual largest centred round annulus. -/
def prop52RoundEnvelope (Ω : Set ℂ) : Set ℂ :=
  {z | ∀ q : Circle, (q : ℂ) * z ∈ Ω}

/-- The round envelope is an actual subdomain of the given plane domain. -/
theorem prop52_roundEnvelope_subset (Ω : Set ℂ) : prop52RoundEnvelope Ω ⊆ Ω := by
  intro z hz
  simpa using hz 1

/-- Compactness of the rotation circle makes the full-circle envelope open.
The domain is constructed directly from Ω, without supplied annular radii. -/
theorem prop52_roundEnvelope_open (Ω : Set ℂ) (hΩ : IsOpen Ω) :
    IsOpen (prop52RoundEnvelope Ω) := by
  let bad : Set (Circle × ℂ) := {p | (p.1 : ℂ) * p.2 ∉ Ω}
  have hbad : IsClosed bad := hΩ.isClosed_compl.preimage
    ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)
  have hp : IsClosed (Prod.snd '' bad) := isClosedMap_snd_of_compactSpace _ hbad
  have heq : prop52RoundEnvelope Ω = (Prod.snd '' bad)ᶜ := by
    ext z
    simp only [prop52RoundEnvelope, bad, mem_ofPred_eq, mem_compl_iff, mem_image, Prod.exists]
    constructor
    · intro hz
      rintro ⟨q, w, hw, rfl⟩
      exact hw (hz q)
    · intro hz q
      by_contra hq
      exact hz ⟨q, z, hq, rfl⟩
  rw [heq]
  exact hp.isOpen_compl

/-- The envelope is invariant under every actual rotation about0. -/
theorem prop52_roundEnvelope_rotation_iff (Ω : Set ℂ) (q : Circle) (z : ℂ) :
    (q : ℂ) * z ∈ prop52RoundEnvelope Ω ↔ z ∈ prop52RoundEnvelope Ω := by
  constructor
  · intro h s
    have hs := h (s * q⁻¹)
    simpa only [Circle.coe_mul, Circle.coe_inv, mul_assoc, inv_mul_cancel_left₀ (Circle.coe_ne_zero q)] using hs
  · intro h s
    have hs := h (s * q)
    simpa only [Circle.coe_mul, mul_assoc] using hs
end MCWDClassification

