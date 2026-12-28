/-
AEGIS Ω. The same Frobenius class and the same dilation density work
at EVERY sufficiently high power of a fixed auxiliary prime, even along
any chosen cofinal subsequence. Scale and rounding API from OpenAI,
openai/math, Primes.Scale, Primes.Round.Proof and Primes.Excess.
-/
module

public import AegisSingleExcessV1
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Proof

@[expose] public section

noncomputable section
namespace AegisOmega.Inert
open Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {K : Type} [Field K] [NumberField K]

theorem persistent {g : Gal(K/ℚ)} {r : ℂ → ℂ}
    (hw : PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K))
    (hreal : ∀ z : ℂ, 1/2 < z.re → z.re < 1 → z.im = 0 → 0 ≤ (r z).re)
    {ρ : ℂ} (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hr : r ρ ≠ 0) :
    ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q → ∃ P : ScaleParams, P.J = J ∧
      ∀ᶠ t : ℕ in atTop, ∃ s : Scale q P, s.b = q^t ∧ s.Excess g⁻¹ := by
  filter_upwards [eventually_ge_atTop 100000, single_excess hw hreal hl hu hr]
    with J hJ hn q hq
  obtain ⟨c, hc, hh⟩ := hn q hq
  refine ⟨⟨J, hJ, c, hc⟩, rfl, ?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  filter_upwards [ht.eventually (eventually_ge_atTop 2), ht.eventually hh,
    ht.eventually (round_statement q J hq hJ)] with t h2 hs hR
  obtain ⟨H, hH, hsm⟩ := hs
  obtain ⟨L, core, hL, hex⟩ := hR H _ _ hH.subset hw.nonneg hw.le hsm
  refine ⟨⟨q^t, (q^t)^J, t*J, h2, rfl, (pow_mul ..).symm, L, core, H, hL, hH⟩, rfl, ?_⟩
  rwa [Scale.Excess, inv_inv]

/-- It is enough to control one cofinal subsequence, with arbitrary gaps.
The subsequence may even be chosen after the scale parameters and the class. -/
def Quiet (K : Type) [Field K] [NumberField K] (q : ℕ) (g : Gal(K/ℚ)) : Prop :=
  ∃ᶠ J : ℕ in atTop, ∀ P : ScaleParams, P.J = J →
    ∃ᶠ t : ℕ in atTop, ∀ s : Scale q P, s.b = q^t → ¬s.Excess g⁻¹

lemma quiet_excludes {g : Gal(K/ℚ)} {r : ℂ → ℂ}
    (hw : PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K))
    (hreal : ∀ z : ℂ, 1/2 < z.re → z.re < 1 → z.im = 0 → 0 ≤ (r z).re)
    {q : ℕ} (hq : 1 < q) (h : Quiet K q g) {ρ : ℂ} (hl : 1/2 < ρ.re) (hu : ρ.re < 1) :
    r ρ = 0 := by
  by_contra hr
  obtain ⟨J, hj, hJ⟩ := (h.and_eventually (persistent hw hreal hl hu hr)).exists
  obtain ⟨P, hP, hf⟩ := hJ q hq
  obtain ⟨t, ht, s, hs, he⟩ := ((hj P hP).and_eventually hf).exists
  exact ht s hs he

#print axioms persistent
#print axioms quiet_excludes
end AegisOmega.Inert
