# Formalization Status (`BlackScholesAmericanPutSharpCalendar`)

**Remaining barriers: 0 of 9 compared theorems. External hypotheses: 0.**

Every compared theorem is proved in Lean under the hypotheses it states, with no cited result assumed,
no `sorry`, no `native_decide`, and only the axioms `propext`, `Classical.choice` and `Quot.sound`. The
proofs are in `Main.lean`. The table names the modules that carry the main steps.

| # | Compared theorem | Status | Main steps in |
|---|---|---|---|
| 1 | `adaptive_calendar_loss` | proved | `RateLimit`, `PresetBounds`, `Far` |
| 2 | `exercise_boundary` | proved | `Boundary`, `Translate` |
| 3 | `zero_loss_classification` | proved | `Far`, `AmericanValue`, `Translate` |
| 4 | `markov_policy_optimal` | proved | `BestAdaptive`, `Policy`, `Compare` |
| 5 | `adaptive_rate` | proved | `RateLimit`, `Rates` |
| 6 | `schedule_lower_bound` | proved | `LowerFinal`, `LowerWindow`, `OscContract`, `Rates` |
| 7 | `explicit_rule_attains_rate` | proved | `RuleConst`, `RuleValue`, `RuleGap`, `Rates` |
| 8 | `dates_needed` | proved | `DatesCount`, `Rates` |
| 9 | `preset_order` | proved | `PresetBounds`, `PresetLower`, `PresetTerms` |

## Published results that Mathlib lacks

The written proof cites three facts about the American put for `r > 0`: the regularity of the value and of
the exercise boundary, the smoothness of the boundary, and the early exercise premium formula. It also
uses Girsanov's theorem. Lean assumes none of them. It proves the monotonicity and continuity of the
boundary directly, bounds the cost of waiting over a gap from both sides instead of using the premium
formula, and uses comparison functions instead of a change of measure.

Mathlib defines Brownian motion but does not construct it. `BrownianExists` constructs one, so the
hypotheses of the theorems can be satisfied.

## What the statements leave out

- The price is the explicit solution `s exp((r - σ²/2) t + σ B_t)` of `dS = r S dt + σ S dB`. The equation
  itself is not stated, because Mathlib has no stochastic integral.
- The theorems claim no limit of `k P_k` and no remainder term in the exponential rate.
