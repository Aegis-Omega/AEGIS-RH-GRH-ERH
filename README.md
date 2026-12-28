# AEGIS Ω · Zeta functions and Dirichlet characters

This Lean project presents five targets for comparison against a standalone [Challenge](Challenge.lean). The proofs in [Solution](Solution.lean) use the AEGIS inert-prime and relative-order arguments. The development builds on earlier mathematics, particularly OpenAI's arithmetic tensor geometry. [Project metadata](formalization.yaml) records attribution, the scope of the statements and AI assistance.

## Statements to review

The challenge imports only Mathlib. Its five theorem bodies are deliberate placeholders. Its eight auxiliary definitions have explicit bodies. Compile the challenge and solution as separate roots. They share declaration names and the solution never imports the challenge.

| Name in `AegisSubmission` | Claim | Immediate proof |
|---|---|---|
| `rh` | Mathlib's `_root_.RiemannHypothesis` | `AegisOmega.Inert.inert_riemannHypothesis` |
| `grh` | Every zero of a primitive Dirichlet character outside its specified integral trivial zeros has real part 1/2 | `Moving.simultaneous`, third component |
| `dirichlet_strip` | Every character at a nonzero modulus, including imprimitive characters, has all its open-strip zeros on the line | `Moving.simultaneous`, second component |
| `erh` | For each number field in any universe, a continuation exists and every admissible continuation has all its open-strip zeros on the line | `Moving.simultaneous`, first component |
| `joint` | The conjunction of the four claims above | `AegisOmega.Moving.joint` |

The comparison targets quantify over all relevant inputs. In the primitive statement `trivialZeros` handles modulus one separately. A continuation for a number field is holomorphic off 1 and agrees with the Dedekind Dirichlet series on the half-plane Re(s) > 1. Its value at 1 is unrestricted. The open strip means 0 < Re(s) < 1. The number-field claim includes existence explicitly.

## Reading the proof

1. **A common quadratic twist.** [AegisInertDetectorV1](src/AegisInertDetectorV1.lean) uses joint selection and the Bagua residue calculation. At a fixed point in the right half of the open strip it obtains a prime `d ≡ 9239 (mod 18480)` with `inert_res d s = −ordL trivial s / 2`. A zeta zero forces a strictly negative real part. The same nontrivial automorphism then violates the bound `Quiet` for every admissible auxiliary parameter. [AegisInertRiemannV1](src/AegisInertRiemannV1.lean) applies `auxiliary` to that field and that automorphism. Reflection gives the exact Mathlib statement.
2. **Relative orders.** For a field `k` inside a normal closure `K`, [AegisMovingOrderV1](src/AegisMovingOrderV1.lean) removes the subgroup fixing `k` pointwise. Its `shifted_order` identifies the order of the continuation with the degree times the sum of residues outside that subgroup, corrected by the rational residue. On the real axis the required sign is a sign of the sum. [AegisMovingCapV1](src/AegisMovingCapV1.lean) combines persistence and the finite upper bound. In [AegisMovingRelativeV1](src/AegisMovingRelativeV1.lean) the resulting identity on 1/2 < Re(s) < 1 is `ord ζₖ = [k : ℚ] · ordL trivial`. [Aegis437MovingZeroV1](src/Aegis437MovingZeroV1.lean) uses the rational zero exclusion proved above. [AegisMovingERHV1](src/AegisMovingERHV1.lean) transfers the result to every admissible continuation and every universe.
3. **Cyclotomic specialization.** [AegisMovingDirichletV1](src/AegisMovingDirichletV1.lean) uses cyclotomic factorization and nonvanishing of the Euler factors removed in changing level. [AegisMovingPrimitiveV1](src/AegisMovingPrimitiveV1.lean) handles the primitive formulation beyond the strip. [AegisMovingJointV1](src/AegisMovingJointV1.lean) packages the statements.

The imported ingredients include the OpenAI finite comparison, Gaussian estimates, continuation and Frobenius results, Tau Ceti, and analytic arguments adapted from work by Levent Alpöge and collaborators. The dependency audit does not find the named final OAI RH, GRH or ERH theorems in the proof graph. It does find 21,454 OAI declarations from 941 modules in the dependency set of `joint`. This is a source-based contribution. The project makes no claim of priority or of independence from those methods.

## Build from sources

Use the [pinned toolchain](lean-toolchain), Lean 4.37.0-rc1 at `0b77e12952ad39077d80d8bd6b66d601f225c321`. Mathlib is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Keep the committed Lake manifest. Linux with working bubblewrap is required for the sandboxed Comparator. The first build obtains pinned dependencies. A full build may require substantial space and time.

```sh
sha256sum -c SHA256SUMS
lake --version
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json --json
```

The last command is the source-build path. The [configuration](comparator.json) names five theorems. Its `definition_names` list is empty because that list designates definition holes to fill. Here the definitions on both sides are concrete, and the comparison follows the references in theorem statements. In a negative control changing the conjunction in `AegisSpec.All` to a disjunction was rejected at that definition.

## Scope of the local results

The 1,349 imported source files came from the joint development. The current port adds module headers, public imports and public sections to 59 of those files without editing their proofs. [SOURCE_MAP.tsv](SOURCE_MAP.tsv) records both the starting and current hashes. The other 1,290 modules used matching earlier objects. All 59 changed modules and Solution passed `lean --trust=0` and `leanchecker` individually. The challenge compiled separately. The five proof roots reported only `propext`, `Classical.choice` and `Quot.sound`.

A direct export of the full loaded environment encountered a local memory limit. For the local check, the compiled solution's dependency set was serialized in parts and read back against the original environment. The comparison found zero differences across 140,267 declaration records, including the extra entries needed for export. The pinned Lean exporter then wrote the relevant declarations. SHA-256 of the uncompressed solution export is `05583615263e807d131569c51958a5705014210b3ea7c4e8b540fc391720347d`.

Lake Comparator accepted this export against the directly exported challenge. It checked statements, the permitted axioms and the default Lean kernel in a sandbox. The pre-exported mode skipped dependency resolution, builds and export. The same solution stream also passed the registry-designated con-ron checker and NanoDa. Only the con-ron executable uses the registry's rc2 override. This local result leaves a clean build of the published snapshot and registry review to the submission process.

## Attribution and records

The [Apache 2.0 license](LICENSE), [OpenAI notice](credits/OAI/README.md), [Tau Ceti license](credits/TauCeti/LICENSE), individual file headers and [historical source mappings](origin/) accompany the sources. [The upstream statements](https://github.com/google-deepmind/formal-conjectures/blob/056f89f594851aeec2851ae99654f0fc7237f683/FormalConjectures/Millennium/RiemannHypothesis.lean) provide a comparison reference. The proof does not import that file.
