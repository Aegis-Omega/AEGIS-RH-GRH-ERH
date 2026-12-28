/-
AEGIS Ω. One-row signed pole selection.
The finite exponential-sum theorem dominant_windows is from OpenAI
(openai/math, Primes.Select.Dominance, Apache-2.0). The second row below
is an auxiliary *nonpositive function*, not a Frobenius class. Every good
window must belong to the first row. No cancellation across classes.
-/
module

public import Mathlib
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Dominance

@[expose] public section

noncomputable section
namespace AegisOmega.Inert
open Filter Real Set Topology
open scoped ComplexConjugate
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection

def mirror (C : ℂ → ℂ) (b : Bool) (z : ℂ) : ℂ :=
  if b then C z else if z.im = 0 then -C z else 0

lemma mirror_nonpos (C : ℂ → ℂ) (z : ℂ) (h : z.im = 0 → 0 ≤ (C z).re)
    (c T u : ℝ) : (mirror C false z * Complex.exp (phase c T u z)).re ≤ 0 := by
  by_cases hz : z.im = 0
  · have him : (phase c T u z).im = 0 := by simp [phase, pow_two, hz]
    simpa [mirror, hz, Complex.mul_re, Complex.exp_re, Complex.exp_im, him] using
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h hz)) (exp_pos (phase c T u z).re).le
  · simp [mirror, hz]

theorem one_row {c B radius : ℝ} {S : Finset ℂ} (hc : 0 < c) (hr : 0 < radius)
    {ρ : ℂ} (hρ : ρ ∈ S) (hB : B < score c ρ 0)
    (C : ℂ → ℂ) (hnz : ∀ z ∈ S, C z ≠ 0)
    (hconj : ∀ z ∈ S, C (conj z) = conj (C z))
    (hpos : ∀ z ∈ S, z.im = 0 → 0 ≤ (C z).re) :
    ∃ a b L ℓ : ℝ, 0 < a ∧ a < b ∧ b < radius ∧ 0 < L ∧ 0 < ℓ ∧
      ∀ᶠ T in atTop, ∀ t, a * T ≤ t → t + L ≤ b * T →
        ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ),
          exp (B * T) ≤ ∑ z ∈ S, (C z * Complex.exp (phase c T u z)).re := by
  have hw := dominant_windows hc hr hρ hB (mirror C)
    (fun z hz => ⟨true, hnz z hz⟩)
    (by
      intro z hz b
      cases b <;> by_cases h : z.im = 0 <;> simp [mirror, hconj z hz, h])
    (by
      intro z _ hz
      simp [mirror, hz])
  obtain ⟨i,a,b,L,ℓ,ha,hab,hb,hL,hℓ,hwin⟩ := hw
  cases i
  · have ht : ∀ᶠ T : ℝ in atTop, L/(b-a) ≤ T := eventually_ge_atTop _
    obtain ⟨T,hw,hT⟩ := (hwin.and ht).exists
    have hroom := (div_le_iff₀ (sub_pos.mpr hab)).mp hT
    obtain ⟨x,_,_,hx⟩ := hw (a*T) le_rfl (by linarith)
    have hs := hx x ⟨le_rfl, le_add_of_nonneg_right hℓ.le⟩
    exact (not_le_of_gt (exp_pos (B*T)) (hs.trans (Finset.sum_nonpos fun z hz =>
      mirror_nonpos C z (hpos _ hz) c T x))).elim
  · exact ⟨a,b,L,ℓ,ha,hab,hb,hL,hℓ,hwin⟩

#print axioms mirror_nonpos
#print axioms one_row
end AegisOmega.Inert
