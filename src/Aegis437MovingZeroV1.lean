/-
AEGIS Ω. Remove all Frobenius elements fixing the embedded field.
Only the moving classes pay for the exclusion. Real-axis control uses the
sign of the total, and works even when individual real residues disagree.
-/
module

public import AegisMovingRelativeV1
public import AegisInertRiemannV1

@[expose] public section

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open NumberField Module
open scoped Classical
noncomputable section
namespace AegisOmega.Moving
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [IsGalois ℚ K]

open Inert

theorem no_moving_zero (i : k →+* K) {f : ℂ → ℂ} (hf : IsContinuation k f)
    (hK : FrobAnalytic K) {z : ℂ} (hl : 1/2 < z.re) (hu : z.re < 1) :
    f z ≠ 0 := by
  have hn : z ≠ 1 := fun h => by simp [h] at hu
  have he := (ZLShim.analyticOrderNatAt_entireL_eq_zero_iff trivial z).mpr
    (by rw [trivial_eq hn]; exact mul_ne_zero (sub_ne_zero.mpr hn) (inert_zero_exclusion z hl))
  have h := relative_order i hf hK hl hu
  have hord : meromorphicOrderAt (meromorphicZeta f) z = 0 := by
    simpa [ordL, he, WithTop.untop₀_eq_zero, hf.order_ne_top] using h
  exact fun hz => (lt_irrefl 0) (hord ▸ hf.order_pos_iff.mpr hz)

theorem moving_line (i : k →+* K) {f : ℂ → ℂ} (hf : IsContinuation k f)
    (hreflect : ReflectsZeros f) (hK : FrobAnalytic K)
    {z : ℂ} (hl : 0 < z.re) (hu : z.re < 1) (hz : f z = 0) : z.re = 1/2 := by
  rcases lt_trichotomy z.re (1/2) with lt | eq | gt
  · exfalso
    apply no_moving_zero i hf hK _ _ (hreflect z hl hu hz) <;>
      simp only [Complex.sub_re, Complex.one_re] <;> linarith
  · exact eq
  · exact (no_moving_zero i hf hK gt hu hz).elim

#print axioms no_moving_zero
#print axioms moving_line
end AegisOmega.Moving

