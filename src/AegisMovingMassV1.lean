/-
AEGIS Ω. All Frobenius classes together give precisely AEGIS zweight,
up to finitely many ramified exceptions. Only the real interval is used. Frobenius vocabulary and local uniqueness from
openai/math, Primes.FrobAPI and Primes.FrobRestrict, Apache-2.0.
-/
module

public import AegisInertResiduesV1

@[expose] public section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.Transcendence.Arith
open Filter Finset ArithmeticFunction
open scoped Classical

noncomputable section
namespace AegisOmega.Moving
open Inert
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Fintype Gal(K/ℚ)]

theorem exhaust (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [Fintype Gal(K/ℚ)] :
    ∀ᶠ p : Nat.Primes in cofinite, ∑ g : Gal(K/ℚ), primeWeight g p =
      dwork (fun n => Λ n) p := by
  filter_upwards [eventually_unramified K] with p h
  have hm : ∑ g : Gal(K/ℚ), mass g p = 1 := by
    rw [← sum_weight_pPlaces K p]
    simp only [mass, frobPlaces, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨g,hg⟩ := exists_isFrob (h v hv)
    rw [sum_eq_single g, ite_eq_left hg]
    · intro j _ hj
      exact ite_eq_right (fun t => hj (t.unique hg))
    · simp
  simp only [primeWeight, ← sum_mul, hm, one_mul, dwork, dLog, vonMangoldt_apply_prime p.property]
  ring

variable {r : Gal(K/ℚ) → ℂ → ℂ}

theorem total_residue
    (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (Module.finrank ℚ K))
    {z : ℂ} (hl : 1/2 < z.re) : (∑ g, r g z) = zres z := by
  have hs := HasResidues.sum (t:=univ) fun i _ => (hr i).hasResidues
  apply HasResidues.unique _ zweight hl
  apply hs.congr_cofinite
  filter_upwards [exhaust K] with p hp
  rw [← Complex.ofReal_sum, hp]

theorem real_zero
    {z : ℂ} (hl : 1/2 < z.re) (hu : z.re < 1) (hi : z.im = 0) : zres z = 0 := by
  have h : z ≠ 1 := fun h => by simp [h] at hu
  have hz : riemannZeta z ≠ 0 := by
    rw [← (show (z.re:ℂ) = z by apply Complex.ext <;> simp [hi])]
    exact ZetaReal.riemannZeta_ofReal_ne_zero (by linarith) hu
  have he := (ZLShim.analyticOrderNatAt_entireL_eq_zero_iff trivial z).mpr
    (by rw [trivial_eq h]; exact mul_ne_zero (sub_ne_zero.mpr h) hz)
  rw [zres, pole, ite_eq_right h, ordL, he, Nat.cast_zero, sub_zero]

#print axioms exhaust
#print axioms total_residue
#print axioms real_zero
end AegisOmega.Moving
