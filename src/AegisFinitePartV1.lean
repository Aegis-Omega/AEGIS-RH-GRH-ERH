/-
AEGIS Ω. Pass the AEGIS punctured-limit convention to a finite part.
The normalization here matches OAI.Primes.HasResidues (openai/math,
Apache-2.0). No L-function besides the given germ is required.
-/
module

public import Mathlib

@[expose] public section

noncomputable section
namespace AegisOmega.Inert
open Filter Topology
variable {F r : ℂ → ℂ}

def part (F r : ℂ → ℂ) (s : ℂ) :=
  limUnder (𝓝[≠] s) (fun t => F t - r s / (t-s))

def Principal (F r : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1/2 < s.re → MeromorphicAt F s ∧
    Tendsto (fun t => (t-s)*F t) (𝓝[≠] s) (𝓝 (r s))

lemma part_eq {s : ℂ} (ha : AnalyticAt ℂ F s)
    (ht : Tendsto (fun t => (t-s)*F t) (𝓝[≠] s) (𝓝 (r s))) :
    r s = 0 ∧ part F r s = F s := by
  have h0 : r s = 0 := by
    have hh : ContinuousAt (fun t => (t-s)*F t) s :=
      (continuousAt_id.sub continuousAt_const).mul ha.continuousAt
    simpa using tendsto_nhds_unique ht (continuousAt_iff_punctured_nhds.mp hh)
  refine ⟨h0, ?_⟩
  simpa [part, h0] using (continuousAt_iff_punctured_nhds.mp ha.continuousAt).limUnder_eq

lemma analytic_part (h : Principal F r) {s : ℂ} (hs : 1/2 < s.re) :
    AnalyticAt ℂ (fun t => part F r t - r s / (t-s)) s := by
  obtain ⟨hm,ht⟩ := h s hs
  have he : F =ᶠ[𝓝[≠] s] part F r := by
    filter_upwards [hm.eventually_analyticAt, eventually_nhdsWithin_of_eventually_nhds
      (((show IsOpen {t : ℂ | 1/2 < t.re} from isOpen_lt continuous_const Complex.continuous_re)).mem_nhds hs)] with t ha hb
    exact (part_eq ha (h t hb).2).2.symm
  let g := Function.update (fun t => (t-s)*F t) s (r s)
  have hg : g s = r s := Function.update_self ..
  have hne : (fun t => (t-s)*F t) =ᶠ[𝓝[≠] s] g := by
    filter_upwards [self_mem_nhdsWithin] with t ha
    simp only [g, Function.update_of_ne (show t ≠ s from ha)]
  have ha : AnalyticAt ℂ g s := by
    refine MeromorphicAt.analyticAt (((by fun_prop : MeromorphicAt (fun t => t-s) s).mul hm).congr hne) ?_
    rw [continuousAt_iff_punctured_nhds, hg]
    exact ht.congr' hne
  have hl : Tendsto (fun t => F t - r s / (t-s)) (𝓝[≠] s) (𝓝 (dslope g s s)) := by
    refine (continuousAt_iff_punctured_nhds.mp
      (continuousAt_dslope_same.mpr ha.differentiableAt)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hne] with t hts heq
    have hn : t ≠ s := hts
    rw [dslope_of_ne _ hn, slope_def_field, hg, ← heq]
    field_simp
  have hp : part F r s = dslope g s s := hl.limUnder_eq
  refine MeromorphicAt.analyticAt ((hm.congr he).sub (by fun_prop)) ?_
  rw [continuousAt_iff_punctured_nhds, sub_self, div_zero, sub_zero, hp]
  exact hl.congr' (he.sub (EventuallyEq.refl ..))

#print axioms analytic_part
end AegisOmega.Inert
