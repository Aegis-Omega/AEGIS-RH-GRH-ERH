/-
AEGIS Ω. Same prime, same box, every divisor level at once.
The original Mesh and TwistBox modules supply the residue and theta inputs.
-/
module

public import AegisPure9239V1

@[expose] public section

open DirichletCharacter Filter Finset
open AegisOmega.GqAnalytic AegisOmega.DiscreteZL.Lift
open AegisOmega.KernelMean.Packet.Dyadic
noncomputable section
namespace AegisOmega.Bagua

variable {d M N : ℕ} [Fact d.Prime] [NeZero N] [NeZero M]

/-- The direction opposite to TwistBox.descend. It needs no assumption on Re(s). -/
lemma divisors_free (hd : d ≠ 2) (hc : N.Coprime d) (hm : M ∣ N) {s : ℂ}
    (h : twistFree d N s) : twistFree d M s := by
  intro ψ hz
  have hn := quadTwist_ne_one d hd (hc.of_dvd_left hm) ψ
  have hl : quadTwist (ψ.changeLevel hm) d =
      changeLevel (Nat.mul_dvd_mul_right hm d) (quadTwist ψ d) := by
    simp [quadTwist, ← changeLevel_trans]
  apply h (ψ.changeLevel hm)
  rw [entL, ite_eq_right hn] at hz
  rw [entL, ite_eq_right (quadTwist_ne_one d hd hc _), hl,
    LFunction_changeLevel _ _ (.inl hn), hz, zero_mul]

theorem weighted_levels {β : ℝ} (hb : 1/2 < β) (H : ℝ) :
    ∀ᶠ U : ℕ in atTop, ∀ (ι : Type*) (J : Finset ι) (a : ι → ℕ → ℂ)
      (P : Finset ℕ), support P U →
    ∃ d : ℕ, ∃ _ : Fact d.Prime, U < d ∧ d ≤ U^4 ∧ d % 18480 = 9239 ∧
      rows J P a d ≤ (U:ℝ)^4 / (classPool U).card * trace J P a ∧
      ∀ (q : ℕ) [NeZero q], q ∣ 18480 → ∀ s : ℂ, β ≤ s.re → |s.im| ≤ H →
        twistFree d q s := by
  filter_upwards [weighted_clean hb H] with U h
  intro ι J a P hp
  obtain ⟨d,hd,hU,hu,hr,hb',hz⟩ := h ι J a P hp
  refine ⟨d,hd,hU,hu,hr,?_,?_⟩
  · simpa only [rows,trace,symbol_at,Complex.ofReal_intCast] using hb'
  · intro q hq hdiv s hs hi
    exact divisors_free (by omega) (residue_class hr).2 hdiv (fun ξ => hz ξ s hs hi)

#print axioms divisors_free
#print axioms weighted_levels
end AegisOmega.Bagua
