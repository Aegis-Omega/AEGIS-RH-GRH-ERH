/-
AEGIS. The three statements from the same pin, checked against a
standalone Mathlib-only specification. This module imports no statement
file from FormalConjectures and no terminal OAI or Alpöge theorem.
-/
module

public import AegisMovingStatementV1
public import AegisInertRiemannV1
public import AegisMovingPrimitiveV1

@[expose] public section

namespace AegisOmega.Moving
universe u

/-- Every number field, the full Dirichlet strip including imprimitive
characters, and the primitive statement excluding only trivial zeros. -/
theorem simultaneous : AegisSpec.Lines.{u} :=
  ⟨continued_erh, lines, Primitive.generalized_riemann_hypothesis⟩

/-- No hypotheses. The RH proof is the signed residue argument of Inert. -/
theorem joint : AegisSpec.All.{u} :=
  ⟨Inert.inert_riemannHypothesis, simultaneous⟩

-- Elaborate each original target directly too, without projecting from joint.
example : _root_.RiemannHypothesis := Inert.inert_riemannHypothesis

example (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (s : ℂ) (hs : χ.LFunction s = 0)
    (hs_nontrivial : s ∉ Int.cast '' AegisSpec.trivialZeros χ) :
    s.re = 1 / 2 :=
  Primitive.generalized_riemann_hypothesis q χ hχ s hs hs_nontrivial

example (K : Type u) [Field K] [NumberField K] : AegisSpec.ExtendedRiemannHypothesis K :=
  extended_riemann_hypothesis K

#check @Inert.inert_riemannHypothesis
#check @Primitive.generalized_riemann_hypothesis
#check @continued_erh
#check @extended_riemann_hypothesis
#print axioms Inert.inert_riemannHypothesis
#print axioms Primitive.generalized_riemann_hypothesis
#print axioms continued_erh
#print axioms extended_riemann_hypothesis
#print axioms simultaneous
#print axioms joint
end AegisOmega.Moving
