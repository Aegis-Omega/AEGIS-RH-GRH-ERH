/-
AEGIS. One-sided selection on a prescribed subfamily.
Uses OpenAI's finite dominant_windows (openai/math 0a7d702b, Apache-2.0)
and AEGIS Inert's mirror_nonpos. The sign is on a SUM, not on each row.
-/
module

public import AegisPositiveShadowV1

@[expose] public section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Selection
open Filter Real Set Topology
open scoped ComplexConjugate

noncomputable section
namespace AegisOmega.Moving
open Inert

variable {ι : Type} [Fintype ι]

def companion (C : ι → ℂ → ℂ) (i : Option ι) (z : ℂ) : ℂ :=
  match i with
  | some j => C j z
  | none => mirror (fun t => ∑ j, C j t) false z

theorem family_window {c B radius : ℝ} {S : Finset ℂ} (hc : 0 < c) (hr : 0 < radius)
    {ρ : ℂ} (hρ : ρ ∈ S) (hB : B < score c ρ 0)
    (C : ι → ℂ → ℂ) (hnz : ∀ z ∈ S, ∃ i, C i z ≠ 0)
    (hconj : ∀ z ∈ S, ∀ i, C i (conj z) = conj (C i z))
    (hpos : ∀ z ∈ S, z.im = 0 → 0 ≤ (∑ i, C i z).re) :
    ∃ i : ι, ∃ a b L ℓ : ℝ, 0 < a ∧ a < b ∧ b < radius ∧ 0 < L ∧ 0 < ℓ ∧
      ∀ᶠ T in atTop, ∀ t, a * T ≤ t → t + L ≤ b * T →
        ∃ x, t ≤ x ∧ x + ℓ ≤ t + L ∧ ∀ u ∈ Icc x (x + ℓ),
          exp (B * T) ≤ ∑ z ∈ S, (C i z * Complex.exp (phase c T u z)).re := by
  have hw := dominant_windows hc hr hρ hB (companion C)
    (by
      intro z hz
      obtain ⟨i,hi⟩ := hnz z hz
      exact ⟨some i,hi⟩)
    (by
      intro z hz i
      cases i with
      | some i => exact hconj _ hz i
      | none =>
        by_cases h : z.im = 0 <;> simp [companion, mirror, hconj z hz, h, map_sum])
    (by
      intro z _ hz
      simp [Fintype.sum_option, companion, mirror, hz])
  obtain ⟨i,a,b,L,ℓ,ha,hab,hb,hL,hℓ,hwin⟩ := hw
  cases i with
  | some i => exact ⟨i,a,b,L,ℓ,ha,hab,hb,hL,hℓ,hwin⟩
  | none =>
    have ht : ∀ᶠ T : ℝ in atTop, L/(b-a) ≤ T := eventually_ge_atTop _
    obtain ⟨T,hw,hT⟩ := (hwin.and ht).exists
    have hroom := (div_le_iff₀ (sub_pos.mpr hab)).mp hT
    obtain ⟨x,_,_,hx⟩ := hw (a*T) le_rfl (by linarith)
    have hs := hx x ⟨le_rfl, le_add_of_nonneg_right hℓ.le⟩
    exact (not_le_of_gt (exp_pos (B*T)) (hs.trans (Finset.sum_nonpos fun z hz =>
      mirror_nonpos (fun t => ∑ j, C j t) z (hpos _ hz) c T x))).elim

#print axioms family_window
end AegisOmega.Moving
