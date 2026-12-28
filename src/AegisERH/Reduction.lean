module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

/-!
# ERH for a number field from a factorization of its Dedekind zeta function

`IsDedekindZeta` and `ExtendedRiemannHypothesis` are copied verbatim from
google-deepmind/formal-conjectures, `FormalConjectures/Millennium/RiemannHypothesis.lean`
(namespace `ERH`, commit 28503fd).

`DirichletLZerosOnLine` is copied verbatim from the statement file of the Lean proof of GRH
(lsernau/grh-lean, `grh-compact/src/Statements.lean`, commit 72fead1).
-/

open Complex NumberField

namespace AegisERH

/-- GRH for all Dirichlet L-functions, in the form proved by the Lean proof of GRH. -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

/-- **Reduction.** Let `ζ_K(s) = ∏ᵢ L(s, χᵢ)` for `Re s > 1`, for a finite family of Dirichlet
characters `χᵢ` of levels `Nᵢ`. Then GRH for Dirichlet L-functions implies ERH for `K`. -/
theorem erh_of_factorization (hGRH : DirichletLZerosOnLine)
    (K : Type*) [Field K] [NumberField K] {ι : Type*} (I : Finset ι) (N : ι → ℕ)
    [∀ i, NeZero (N i)] (χ : (i : ι) → DirichletCharacter ℂ (N i))
    (hfac : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = ∏ i ∈ I, (χ i).LFunction s) :
    ExtendedRiemannHypothesis K := by
  intro Z ⟨hZ, hZK⟩ s hs0 hs1 hZs
  have hs : s ≠ 1 := fun h ↦ by simp [h] at hs1
  set F : ℂ → ℂ := fun t ↦ ∏ i ∈ I, (χ i).LFunction t
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) _)
      |>.isPreconnected
  have hdiff : DifferentiableOn ℂ F {1}ᶜ := fun t ht ↦
    (DifferentiableAt.fun_finsetProd fun i _ ↦
      DirichletCharacter.differentiableAt_LFunction (χ i) t (.inl ht)).differentiableWithinAt
  have heq : Set.EqOn Z F {1}ᶜ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
      (hZ.analyticOnNhd isOpen_compl_singleton) (hdiff.analyticOnNhd isOpen_compl_singleton)
      hpc (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num) ?_
    refine Filter.eventually_of_mem (U := {t : ℂ | 1 < t.re}) ?_ (fun t ht ↦ ?_)
    · exact (continuous_re.isOpen_preimage (Set.Ioi 1) isOpen_Ioi).mem_nhds
        (show (2 : ℂ).re ∈ Set.Ioi 1 by norm_num)
    · rw [hZK t ht, hfac t ht]
  have h0 : F s = 0 := heq hs ▸ hZs
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
  exact hGRH (N i) (χ i) s hs0 hs1 hi

end AegisERH
