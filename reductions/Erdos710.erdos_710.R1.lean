import FormalConjectures.ErdosProblems.«710»

/-!
# Reduction of Erdős 710 to the sharp one-sided estimates and the answer bridge

The pinned upstream statement is

`(fun n => (f n : ℝ)) ~[atTop] erdos_710.answer`,

where `erdos_710.answer` is an uninterpreted placeholder.  Consequently the
literal target cannot be proved from the definitions alone: the value of `answer` is
not known.  This reduction separates the two independent obligations.

* `H1` states that the placeholder is asymptotic to the explicit candidate
  `(sqrt 2 / e) n sqrt(log n)`.  This is a statement about the *formalization*, not
  about `f`; it becomes definitional once upstream defines `answer` by that formula.
* `H2` is the sharp lower estimate: every constant below `sqrt 2 / e` is eventually a
  lower bound for `f n / (n sqrt(log n))`.
* `H3` is the sharp upper estimate: every constant above `sqrt 2 / e` is eventually an
  upper bound.

`main` derives the required equivalence from the two one-sided estimates, by the usual
order characterization of convergence.  Both estimates are proved for the same function
in the companion development `Ghuffy1/erdos710-lean` (the formalized proof of
`f(n) ~ (sqrt 2 / e) n sqrt(log n)`); this file isolates exactly what a port of that
development has to supply in the pinned environment, plus the upstream answer bridge.
-/

namespace OMA.R_Erdos710_erdos_710_R1

open Filter Asymptotics
open Erdos710

noncomputable section

/-- The upstream placeholder `answer` is asymptotic to the explicit candidate. -/
def H1 : Prop :=
  erdos_710.answer ~[atTop]
    fun n : ℕ => Real.sqrt 2 / Real.exp 1 * ((n : ℝ) * Real.sqrt (Real.log (n : ℝ)))

/-- Sharp lower estimate: every constant below `sqrt 2 / e` is eventually below
`f n / (n sqrt(log n))`. -/
def H2 : Prop :=
  ∀ c : ℝ, c < Real.sqrt 2 / Real.exp 1 →
    ∀ᶠ n : ℕ in atTop,
      c * ((n : ℝ) * Real.sqrt (Real.log (n : ℝ))) ≤ (f n : ℝ)

/-- Sharp upper estimate: every constant above `sqrt 2 / e` is eventually above
`f n / (n sqrt(log n))`. -/
def H3 : Prop :=
  ∀ c : ℝ, Real.sqrt 2 / Real.exp 1 < c →
    ∀ᶠ n : ℕ in atTop,
      (f n : ℝ) ≤ c * ((n : ℝ) * Real.sqrt (Real.log (n : ℝ)))

lemma scale_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact mul_pos (by linarith) (Real.sqrt_pos.2 (Real.log_pos hn'))

lemma eventually_scale_pos :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact scale_pos hn

lemma ratio_tendsto (h2 : H2) (h3 : H3) :
    Tendsto
      (fun n : ℕ => (f n : ℝ) / ((n : ℝ) * Real.sqrt (Real.log (n : ℝ))))
      atTop (nhds (Real.sqrt 2 / Real.exp 1)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have hc : (a + Real.sqrt 2 / Real.exp 1) / 2 < Real.sqrt 2 / Real.exp 1 := by
      linarith
    filter_upwards [h2 _ hc, eventually_scale_pos] with n hn hs
    have hr := (le_div_iff₀ hs).2 hn
    linarith
  · intro a ha
    have hc : Real.sqrt 2 / Real.exp 1 < (a + Real.sqrt 2 / Real.exp 1) / 2 := by
      linarith
    filter_upwards [h3 _ hc, eventually_scale_pos] with n hn hs
    have hr := (div_le_iff₀ hs).2 hn
    linarith

theorem main : H1 → H2 → H3 → type_of% @Erdos710.erdos_710 := by
  intro h1 h2 h3
  have hf : (fun n : ℕ => (f n : ℝ)) ~[atTop]
      fun n : ℕ => Real.sqrt 2 / Real.exp 1 * ((n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
    apply isEquivalent_of_tendsto_one
    change Tendsto
      (fun n : ℕ =>
        (f n : ℝ) /
          (Real.sqrt 2 / Real.exp 1 * ((n : ℝ) * Real.sqrt (Real.log (n : ℝ)))))
      atTop (nhds 1)
    have hr := (ratio_tendsto h2 h3).div_const (Real.sqrt 2 / Real.exp 1)
    have hK : Real.sqrt 2 / Real.exp 1 ≠ 0 := by positivity
    simpa only [Pi.div_apply, div_div, mul_comm, div_self hK] using hr
  exact hf.trans h1.symm

end

end OMA.R_Erdos710_erdos_710_R1
