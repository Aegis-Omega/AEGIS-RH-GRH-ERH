module

public import AegisMovingJointV1

public section

namespace AegisSubmission
universe u

/-- Mathlib's exact Riemann hypothesis. -/
theorem rh : _root_.RiemannHypothesis := by
  exact AegisOmega.Inert.inert_riemannHypothesis

/-- Primitive Dirichlet GRH, with all excluded trivial zeros stated explicitly. -/
theorem grh : AegisSpec.Generalized := by
  exact (AegisOmega.Moving.simultaneous.{0}).2.2

/-- The full strip for all Dirichlet characters at all nonzero moduli. -/
theorem dirichlet_strip : AegisSpec.DirichletLZerosOnLine := by
  exact (AegisOmega.Moving.simultaneous.{0}).2.1

/-- Existence of the continuation and ERH for every number field, in any universe. -/
theorem erh : AegisSpec.NumberFields.{u} := by
  exact (AegisOmega.Moving.simultaneous.{u}).1

/-- All four statements together, without additional hypotheses. -/
theorem joint : AegisSpec.All.{u} := by
  exact AegisOmega.Moving.joint.{u}
end AegisSubmission
