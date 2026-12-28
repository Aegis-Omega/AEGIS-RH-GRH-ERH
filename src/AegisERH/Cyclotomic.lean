module

public import AegisERH.Reduction
public import TauCeti.NumberTheory.NumberField.Cyclotomic.DedekindZeta

@[expose] public section

/-!
# ERH for cyclotomic fields from GRH for Dirichlet L-functions

The factorization `ζ_K(s) = ∏_{χ mod n} L(s, χ*)` (`χ*` the primitive character inducing `χ`),
for `Re s > 1`, is TauCeti's `TauCeti.NumberField.dedekindZeta_eq_prod_LFunction_primitiveCharacter`.
-/

namespace AegisERH

/-- **ERH for every cyclotomic field, from GRH.** If GRH holds for all Dirichlet L-functions, then
for every `n ≠ 0` and every `n`-th cyclotomic extension `K` of `ℚ` (for example `ℚ(ζ₉)`), every
zero of the continued Dedekind zeta function of `K` in the critical strip lies on `Re s = 1/2`. -/
theorem erh_cyclotomic (hGRH : DirichletLZerosOnLine) (n : ℕ) [NeZero n]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K] :
    ExtendedRiemannHypothesis K :=
  erh_of_factorization hGRH K Finset.univ (fun χ : DirichletCharacter ℂ n ↦ χ.conductor)
    (fun χ ↦ χ.primitiveCharacter)
    (fun _ hs ↦ TauCeti.NumberField.dedekindZeta_eq_prod_LFunction_primitiveCharacter (n := n) hs)

/-- **Witness.** `s ↦ ∏_{χ mod n} L(s, χ*)` is a Dedekind zeta function of `K` in the sense of
`IsDedekindZeta`: holomorphic off `s = 1` and equal to `ζ_K` on `Re s > 1`. -/
theorem isDedekindZeta_prod_primitive (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] :
    IsDedekindZeta K fun s ↦ ∏ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction s :=
  ⟨fun t ht ↦ (DifferentiableAt.fun_finsetProd fun _χ _ ↦
      DirichletCharacter.differentiableAt_LFunction _ t (.inl ht)).differentiableWithinAt,
    fun _ hs ↦ (TauCeti.NumberField.dedekindZeta_eq_prod_LFunction_primitiveCharacter
      (n := n) hs).symm⟩

/-- `ExtendedRiemannHypothesis K` is not vacuous for cyclotomic `K`: a continuation exists. -/
theorem exists_isDedekindZeta (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] : ∃ Z, IsDedekindZeta K Z :=
  ⟨_, isDedekindZeta_prod_primitive n K⟩

/-- The vortex field of PROBOJ: `ℚ(ζ₉)`, whose Galois group is `(ℤ/9)ˣ`, the six vortex classes. -/
theorem erh_cyclotomic_nine (hGRH : DirichletLZerosOnLine) :
    ExtendedRiemannHypothesis (CyclotomicField 9 ℚ) :=
  @erh_cyclotomic hGRH 9 _ (CyclotomicField 9 ℚ) _ _
    (CyclotomicField.isCyclotomicExtension 9 ℚ)

end AegisERH
