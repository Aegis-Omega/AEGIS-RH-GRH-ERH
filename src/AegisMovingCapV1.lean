/-
AEGIS Ω. Detect an excess on one specified moving family.
Rounding is due to OpenAI. Adapted from AegisPersistentBandV1.
Only a simultaneous quiet subsequence on that family is used.
-/
module

public import AegisMovingExcessV1
public import AegisQuietPrimeV1

@[expose] public section

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Filter NumberField

noncomputable section
namespace AegisOmega.Moving
open Inert
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

def SparseCap (q : ℕ) (u : ι → Gal(K/ℚ)) : Prop :=
  ∃ᶠ J : ℕ in atTop, ∀ i : ι, ∀ P : ScaleParams, P.J = J →
    ∃ᶠ t : ℕ in atTop, ∀ s : Scale q P, s.b = q^t → ¬s.Excess (u i)⁻¹

theorem family_persistent (u : ι → Gal(K/ℚ)) {r : ι → ℂ → ℂ}
    (hw : ∀ i, PrimeAnalytic (primeWeight (u i)) (r i) (Module.finrank ℚ K))
    (hreal : ∀ z : ℂ, 1/2 < z.re → z.re < 1 → z.im = 0 → 0 ≤ (∑ i, r i z).re)
    {ρ : ℂ} (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hr : ∃ i, r i ρ ≠ 0) :
    ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q → ∃ i : ι, ∃ P : ScaleParams, P.J = J ∧
      ∀ᶠ t : ℕ in atTop, ∃ s : Scale q P, s.b = q^t ∧ s.Excess (u i)⁻¹ := by
  filter_upwards [eventually_ge_atTop 100000, family_excess hw hreal hl hu hr]
    with J hJ hn q hq
  obtain ⟨i, c, hc, hh⟩ := hn q hq
  refine ⟨i, ⟨J, hJ, c, hc⟩, rfl, ?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  filter_upwards [ht.eventually (eventually_ge_atTop 2), ht.eventually hh,
    ht.eventually (round_statement q J hq hJ)] with t h2 hs hR
  obtain ⟨H, hH, hsm⟩ := hs
  obtain ⟨L, core, hL, hex⟩ := hR H _ _ hH.subset (hw i).nonneg (hw i).le hsm
  refine ⟨⟨q^t, (q^t)^J, t*J, h2, rfl, (pow_mul ..).symm, L, core, H, hL, hH⟩, rfl, ?_⟩
  rwa [Scale.Excess, inv_inv]

theorem family_vanish (u : ι → Gal(K/ℚ)) {r : ι → ℂ → ℂ}
    (hw : ∀ i, PrimeAnalytic (primeWeight (u i)) (r i) (Module.finrank ℚ K))
    (hreal : ∀ z : ℂ, 1/2 < z.re → z.re < 1 → z.im = 0 → 0 ≤ (∑ i, r i z).re)
    {q : ℕ} (hq : 1 < q) (h : SparseCap q u) {ρ : ℂ}
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) : ∀ i, r i ρ = 0 := by
  intro i
  by_contra hi
  obtain ⟨J,hJ,hp⟩ := (h.and_eventually (family_persistent u hw hreal hl hu ⟨i,hi⟩)).exists
  obtain ⟨j,P,hP,hf⟩ := hp q hq
  obtain ⟨t,ht,s,hs,he⟩ := ((hJ j P hP).and_eventually hf).exists
  exact ht s hs he

omit [Fintype ι] in
theorem moving_cap [IsGalois ℚ K] (hK : FrobAnalytic K) (u : ι → Gal(K/ℚ)) :
    ∃ q, 1 < q ∧ SparseCap q u := by
  obtain ⟨Q,hQ⟩ := hasDigitPrimes K 1000000
  have hq := Q.prime_q.one_lt
  refine ⟨Q.q, hq, Eventually.frequently (Eventually.of_forall fun _ i P _ => ?_)⟩
  exact ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually
    (finite_cap K (chebotarev K hK) Q hQ.le (u i) P)).frequently

#print axioms family_persistent
#print axioms family_vanish
#print axioms moving_cap
end AegisOmega.Moving
