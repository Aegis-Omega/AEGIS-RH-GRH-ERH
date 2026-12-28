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
/-
AEGIS Ω. Signed inert channel: one selected quadratic field at level one.
Reuses the functional-equation step of AegisMeshZLV1.lean. The finite
comparison and Gaussian input are credited to OpenAI in AegisQuietPrimeV1
and AegisSingleExcessV1. This is not a method independent of ATG.
-/
module

public import AegisInertDetectorV1
public import AegisQuietPrimeV1

@[expose] public section

namespace AegisOmega.Inert
open Complex

theorem inert_zero_exclusion (s : ℂ) (hl : 1/2 < s.re) : riemannZeta s ≠ 0 := by
  by_cases hu : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hu
  intro hz
  obtain ⟨d,_,g,_,hf,hd⟩ := detected_channel s hl (lt_of_not_ge hu) hz
  obtain ⟨q,hq,h⟩ := auxiliary (FieldD d.val) hf
  exact hd q hq (h g)

/-- Reflection for the exact Mathlib statement. -/
theorem reflect_upper (hupper : ∀ s : ℂ, 1/2 < s.re → riemannZeta s ≠ 0) :
    _root_.RiemannHypothesis := by
  intro s hs htrivial hs1
  have hle : s.re ≤ 1/2 := by
    by_contra! h
    exact hupper s h hs
  have hge : 1/2 ≤ s.re := by
    by_contra! h
    have hs0 : s ≠ 0 := by
      intro e
      subst s
      rw [riemannZeta_zero] at hs
      norm_num at hs
    have hΓ : Gammaℝ s ≠ 0 := by
      intro hg
      obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
      cases n with
      | zero => exact hs0 (by simpa using hn)
      | succ n =>
        apply htrivial
        refine ⟨n, ?_⟩
        push_cast at hn
        calc s = -(2 * ((n : ℂ) + 1)) := hn
             _ = -2 * ((n : ℂ) + 1) := by ring
    have hc : completedRiemannZeta s = 0 := by
      have he := (div_eq_iff hΓ).mp ((riemannZeta_def_of_ne_zero hs0).symm.trans hs)
      simpa using he
    have ht : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hz : riemannZeta (1-s) = 0 := by
      rw [riemannZeta_def_of_ne_zero ht, completedRiemannZeta_one_sub, hc, zero_div]
    apply hupper (1-s) ?_ hz
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  exact le_antisymm hle hge

theorem inert_riemannHypothesis : _root_.RiemannHypothesis := by
  exact reflect_upper inert_zero_exclusion

#check @AegisOmega.Inert.inert_riemannHypothesis
#print axioms inert_zero_exclusion
#print axioms reflect_upper
#print axioms AegisOmega.Inert.inert_riemannHypothesis
end AegisOmega.Inert
