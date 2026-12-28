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
module

public import Mathlib

@[expose] public section

/- AEGIS. Standalone target definitions. Exact inputs from
FormalConjectures/Millennium/RiemannHypothesis.lean, blob
d61564428c03040e5d0161bc03721333dabdea19 on PR 104.
The primitive theorem header is here universally quantified.
The strip predicate is copied from Research Lanes, AegisERH.Reduction. -/
open Complex NumberField
open scoped Classical
noncomputable section
namespace AegisSpec
universe u

def trivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ) } else
    if χ.Odd then { -2 * n - 1 | (n : ℕ) } else
      { - 2 * n | (n : ℕ) }

def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def Generalized : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (_hχ : χ.IsPrimitive) (s : ℂ) (_hs : χ.LFunction s = 0)
    (_hs_nontrivial : s ∉ Int.cast '' trivialZeros χ),
    s.re = 1 / 2

def NumberFields : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], (∃ Z, IsDedekindZeta K Z) ∧ ExtendedRiemannHypothesis K

def Lines : Prop := NumberFields.{u} ∧ DirichletLZerosOnLine ∧ Generalized

def All : Prop := _root_.RiemannHypothesis ∧ Lines.{u}

#print AegisSpec.All
#print AegisSpec.NumberFields
#print AegisSpec.Generalized
end AegisSpec
