/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- This file was copied from openai/math (lean/OAI) and was modified. -/
/-
AEGIS Ω. Adapted from OpenAI, Primes/Select/Proof.lean (Apache-2.0):
same integer scale and error estimates, generalised from AegisSingleExcessV1 to any
prescribed family with nonnegative total real residue. The winning row
belongs to the given family. Uses AegisMovingMirrorV1.
-/
module

public import AegisOAIWindowSliceV1
public import AegisMovingMirrorV1
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Proof
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.DirichletAPI

@[expose] public section

noncomputable section
namespace AegisOmega.Moving
open Inert
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Selection Filter Real Set Topology Packing
open scoped ComplexConjugate

theorem family_excess {ι : Type} [Fintype ι]
    {w : ι → Nat.Primes → ℝ} {r : ι → ℂ → ℂ} {d : ℕ}
    (hw : ∀ i, PrimeAnalytic (w i) (r i) d)
    (hreal : ∀ z : ℂ, 1 / 2 < z.re → z.re < 1 → z.im = 0 → 0 ≤ (∑ i, r i z).re)
    {ρ : ℂ} (hρ₀ : 1 / 2 < ρ.re) (hρ₁ : ρ.re < 1) (hρ : ∃ i, r i ρ ≠ 0) :
    ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q →
      ∃ i c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        ∃ H, RegularH b (b ^ J) c H ∧ Smoothed b (b ^ J) q H d (w i) := by
  have hmain : ∀ i, r i 1 = 1 / (d : ℂ) := fun i => by simp [(hw i).boundary 1 (by simp)]
  have hexp := Gaussian.explicit hw
  -- For all sufficiently large J we can use ρ as the witness.
  have hsmall := delta_limit.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))
  have hsmall' := delta_limit.eventually
    (gt_mem_nhds (div_pos (sub_pos.mpr hρ₀) (show (0 : ℝ) < 10 by norm_num)))
  filter_upwards [eventually_gt_atTop 0, hsmall, hsmall'] with J hJ hδ₁ hδ₂ q hq
  let δ := delta J
  have hδ := delta_pos J
  have hρδ : 1 / 2 + 10 * δ < ρ.re := by
    change δ < _ at hδ₂
    linarith
  -- Get the explicit formula at period log q for one sufficiently small
  -- c > 0 so that ρ's score is high.
  let B := -1 / 2 + 6 * δ
  have hnear : ∀ᶠ c in 𝓝[>] (0 : ℝ), B < score c ρ 0 := by
    have hc : Continuous (fun c => score c ρ 0) := by unfold score; fun_prop
    have : B < score 0 ρ 0 := by unfold score B; linarith
    exact (hc.continuousAt.eventually (lt_mem_nhds this)).filter_mono nhdsWithin_le_nhds
  specialize hexp δ hδ hδ₁ ρ hρδ hρ₁ hρ
  obtain ⟨c, hc, hscore, S, hρS, _, hS, hnz, hexp⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hnear.and hexp)).exists
  obtain ⟨A, hA, hAc, hAr, hexp⟩ := hexp (log q) (log_pos (by exact_mod_cast hq))
  let C (i : ι) (z : ℂ) := r i z * A z
  have hd := family_window hc (div_pos hδ (show (0 : ℝ) < 50 by norm_num)) hρS hscore C
    (fun z hz => (hnz z hz).imp fun _ he => mul_ne_zero he (hA _ hz))
    (by
      intro z hz i
      unfold C
      rw [map_mul, (hw i).conj (hS _ hz).1, hAc _ hz])
    (by
      intro z hz him
      have hi : (A z).im = 0 := Complex.conj_eq_iff_im.mp (by
        rw [← hAc z hz, Complex.conj_eq_iff_im.mpr him])
      unfold C
      rw [← Finset.sum_mul, Complex.mul_re, hi, mul_zero, sub_zero]
      exact mul_nonneg (hreal _ (hS _ hz).1 (hS _ hz).2 him) (hAr z hz him).le)
  obtain ⟨i, lo, hi, L, ℓ, hlo, hwidth, hhi, hL, hℓ, hd⟩ := hd
  -- Pack the good windows into regular bands.
  obtain ⟨k, hk, hpack⟩ := pack hlo hwidth hL hℓ
  refine ⟨i, k, hk, ?_⟩
  have hm : Tendsto (fun b : ℕ => log ((b ^ J : ℕ) : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop hJ.ne'))
  filter_upwards [eventually_ge_atTop 4, hm.eventually (eventually_ge_atTop (1 / k)),
    (scale_limit J).eventually hd, (scale_limit J).eventually hexp] with b hb hm₁ hd hexp
  let m := b ^ J
  let T := log (Xval b m)
  obtain ⟨hscale, hm₂⟩ := scale_logs J b
  have hb' : 1 < (b : ℝ) := by exact_mod_cast show 1 < b from by omega
  have hlog := log_pos hb'
  have hT : 0 < T := pos_of_mul_pos_right (by rw [hscale]; positivity) hδ.le
  have hmT : log m ≤ T := by
    rw [hm₂]
    exact mul_le_of_le_one_left hT.le (by linarith)
  have hhiT : hi * T ≤ log b := by
    linarith [mul_le_mul_of_nonneg_right hhi.le hT.le]
  obtain ⟨H, hH, hgood⟩ := hpack b m T _ (by omega) hm₁ hmT hhiT hd
  obtain ⟨W, hW, hlip, hper, hbound⟩ := hexp
  refine ⟨H, hH, W, hW, hlip, hper, ?_⟩
  -- The dominant signal more than absorbs the error.
  intro s hs
  obtain ⟨⟨hs₀, hslog⟩, hsum⟩ := hgood s hs
  refine le_trans ?_ (hbound i (log s) _ (by rw [abs_of_nonneg hs₀]; linarith) (by linarith))
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast pow_pos (show 0 < b by omega) J
  have hmarg := error_margin (by exact_mod_cast hb) hm₀ hscale hm₂
  have hmain' : log q / d = log q * (r i 1).re := by
    rw [hmain i, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re, mul_one_div]
  rw [hmain', add_sub_assoc]
  exact add_le_add le_rfl (le_sub_iff_add_le.mpr (hmarg.trans hsum))

#print axioms family_excess
end AegisOmega.Moving
