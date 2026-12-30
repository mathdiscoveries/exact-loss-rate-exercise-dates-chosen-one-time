# How the Lean proof runs

`proof.md` is the written proof. Lean proves the same nine statements, partly by another route. This
file says which Lean theorem proves each lemma or separate argument, and where the route differs.
All names are in the namespace `BlackScholesAmericanPutSharpCalendar`, and the module is given in
brackets.

## Why the route differs

The written proof cites three published facts for `r > 0`: the regularity of the American value and
the boundary (F1), the smoothness of the boundary (F2), and the early exercise premium formula (F3).
It also uses Girsanov's theorem and a time change by Ito's formula. Mathlib has none of these. The
Lean proof needs none of them and assumes nothing in their place.

- **Coordinates.** Prices are `x = log s / sigma` and time is the time to go `t`. The discounted
  Gaussian transition is `evo` [Kernel], `Dyn n t x` is the value with time to go `t` when `n`
  further dates may be picked before the expiry [Dynamic], and `val` is its limit in `n` [Value].
  `american_eq_val` [AmericanValue] proves that `val` is the American value for `r >= 0`.
- **In place of (F1) and (F2).** `exc = val - (K - e^{sigma x})` is nonnegative, nondecreasing in `x`
  and in the time to go, and continuous [Value]. Its zero set is a half-line `(-oo, bd t]`, and `bd`
  is continuous and monotone [Boundary]. Smoothness is not used. The lower bound works near one time
  at which the monotone function `bd` satisfies a Lipschitz bound (`exists_good_time` [LowerRate]).
- **In place of (F3) and the loss formula (3.1).** `cost t h x = val t x - evo h (val (t - h)) x` is
  the loss from not being allowed to exercise during a gap `h`. It is additive over gaps
  (`cost_split`) and nonnegative. The two bounds for it use different levels.
  - *Upper bound, with a level above the exercise region* (`cost_le_hitP` [Cost]). Suppose the exercise region
    stays strictly below the level `b` until the end of the gap, and at each time `u` in `[0, h)` of the gap the
    probability of being at or below `b` is at most `q`. Then the cost is at most `r K h q`.
  - *Lower bound, with a level strictly inside the exercise region* (`hitP_le_cost` [CostLower]). Suppose `β` is
    in the exercise region at the start of the gap, `d > 0` and `0 <= h' < h`, and at each time `u` in `[h', h]` of
    the gap the probability of being at or below `β - d` is at least `q >= 0`. Then the cost is at least
    `r K e^{-r h} (h - h') q / 2`.

  These two bounds are all that is used of (3.1). In the
  recursion, the loss from one gap followed by the best use of `n` further dates is the cost of the gap plus
  the discounted transition of `lossN n` (`cost_add_evo_lossN` [LowerWindow]).

## The written proof, step by step

### Preliminaries on schedules

| step | Lean |
|---|---|
| `D_k` and `P_k` are nonincreasing in `k` | `adaptLoss_anti`, `presetLoss_anti` [Calendar] |
| `0 <= D_k <= P_k` | `adaptLoss_nonneg`, `adaptLoss_le_presetLoss` [Translate] |
| for `k >= 1` on a nonempty space, the sets of distinct dates of preset schedules are exactly the subsets of `[0, T]` with at most `k` elements containing `T` | `exists_preset_of_finset`, `exists_finset_of_preset` [Calendar] |
| the decision at `tau_i` is known at `tau_i` | `past_decision` [Calendar] |
| almost surely on `{theta > tau_i}`, `i < k` and `theta >= tau_{i+1}` | `next_le_exercise` [Calendar] |
| `F_0` is trivial up to null sets | `prob_zero_or_one` [ZeroOne] |
| the next date is a.s. constant when the current one is a.s. `0` | `next_ae_const` [ZeroOne] |

### Section 1, `r <= 0`

| step | Lean |
|---|---|
| the Jensen inequality for the discounted payoff | `pay_le_evo_of_nonpos` [AmericanValue] |
| no exercise time beats the expiry | `gain_le_expiry` [AmericanValue] |
| `A` is the European value | `american_eq_expiry` [AmericanValue] |
| `D_k = P_k = 0` | `presetLoss_eq_zero_of_nonpos` [Translate], `zero_loss_classification` [Main] |

### Section 2, part (b)

`U_m(t, s)` is `Dyn r σ K (m - 1) (T - t) (log s / σ)`.

| step | Lean |
|---|---|
| `U_m` is continuous, `0 <= U_m <= K e^{\|r\| T}`, `U_m(T, .) = g` | `continuous_dyn`, `dyn_nonneg`, `dyn_abs_le`, `dyn_zero_time` [Dynamic] |
| the least maximiser `q_m` is Borel | `measurable_leastArg`, `measurable_bestFrac` [Argmax] |
| the Markov property at `tau_i` with `tau_{i+1}` known at `tau_i` | `step_integral` [StoppedStep] |
| the upper bound (2.1) for all schedules | `compare_le` [Compare], `schedule_le` [Policy] |
| the bound (2.2) | `adaptive_le_cont` [BestAdaptive] |
| attainment by a Markov policy | `opt_policy_ge`, `exists_optimal`, `bestValue_adaptive` [BestAdaptive] |
| part (b) | `markov_policy_optimal` [Main] |

(2.1) bounds a conditional expectation at each date. Lean does not state it in that form. `compare_le`
proves the resulting bound for the value itself, by induction over the dates, with integrals over events
known at each date.

### Section 3

| step | Lean |
|---|---|
| (F1), the parts that are used | `continuous_val`, `pay_le_val`, `val_zero`, `val_mono`, `monotone_exc` [Value], `antitone_val` [WrittenBounds], `val_eq_pay_iff` [Far], `continuous_bd`, `antitone_bd`, `bd_lt` [Boundary], `exercise_boundary` [Main] |
| (F2), (F3), (3.1) | not used, replaced by `cost` as explained above |
| Lemma 1 (i) | `excess_le`, `excess_le_sqrt` [WrittenBounds] |
| Lemma 1 (ii) | `le_excess` [WrittenBounds], for every `t < T`, not only `t <= 3T/4` |
| Lemma 2 | `measurableSet_dateAfter`, `isStoppingTime_dateAfter`, `dateAfter_le_expiry`, `lt_dateAfter` [NextDate] |

### Section 4, part (a)

`cost_pos` [Far] is the case `k = 1`, `preset_two` and `presetLoss_le` [Translate] the case
`A = g(S_0)`, and `lossN_pos` [Far] the strict inequality. Together they give
`zero_loss_classification` [Main].

### Section 5, part (e) and the upper bound

| step | Lean |
|---|---|
| the largest allowed gap exists, is positive, and one constraint is an equality there | `ruleGaps_greatest`, `ruleGaps_maximal` [RuleGap], `ruleGap_pos` [RuleRecursion] |
| the gap is a Borel function | replaced: `measurable_ruleNext` [RuleGap] proves that the next date is a Borel function of time and price |
| Proposition 3 with the recursion (5.1) | `rule_recursion` [RuleRecursion], first property |
| the running cost | `rule_cost_le_sharp` [RuleRecursion] |
| the loss still to come after `t + h`, (5.2) and (5.3) | replaced: `rule_contract` [UpperContract] bounds the discounted transition over the gap of `rootMaj`, the square-root bound cut off at the value |
| `p(v)^2 - (1 + v) = (v^4 / 256)(20 - 4v + v^2)` and `(1 + v)^{1/2} <= p(v)` | `root_poly_identity`, `sqrt_le_cubic` [WrittenBounds] |
| (5.4), the loss of the rule is at most `C_{k-1} sqrt(Y_0)` | `rule_recursion` [RuleRecursion], second property |
| the choice of `x_n`, the recursion for `L_n` and the lower limit of `L_n / sqrt n` | replaced: `exists_rule_constants` [RuleConst] constructs another sequence `x_n` with constants `C_n` that decay fast enough, and `exists_rule` [Rates] proves that the rule with that sequence loses at most `K exp(-(1 - eps) sqrt(k/8))` for all large `k` |
| the rule is a Markov policy | `rule_policy` [RuleValue] |
| part (e) and (5.5) | `explicit_rule_attains_rate` [Main], `adaptLoss_upper` [Rates] |

Differences:

- In `rule_recursion` the loss still to come is any function `l` between `0` and the American value
  with the assumed bound. It need not be the loss of a rule. The constant is
  `Γ = r K (T + 1) e^{β T}`. In `proof.md` it has `T^{3/4}` in place of `T + 1`. The rate `β = 2c/y_0`
  is the same.
- The expected square root is bounded with a quartic polynomial that holds on the whole line
  (`sqrt_le_poly`, `integral_sqrt_le` [RootMoment]). So the event `v < -1` needs no separate estimate.
- The parameters are `x_n = q / sqrt(n + N)` with `q = 4 / sqrt 8`, not defined through `L_{n-1}`. The
  constants `C_n = A exp(-κ sqrt(n + N))` then satisfy the recursion (`exists_step_constants`
  [StepConst]).

### Section 6, part (d)

Proposition 4 is `dates_ge_explicit` [WrittenBounds], with the same constant
`e^{-2ω}(1 - η) / λ`, `λ = 1/8 + π²/(8m²)`. Part (d) is `schedule_lower_bound` [Main]. The function `psi`
and its properties are `killed_spec` [WrittenBounds].

The argument in 6.1 to 6.5 changes the measure and follows one path. Lean replaces it by a comparison
function, which needs no change of measure. The constant `1/8 + (small)` comes from the same
operator.

1. The test function is `osc θ a y = sqrt(y) (cos(θ log(y/a)) + 1/2)^+` on one period [OscTest]. It
   plays the part of `psi`: it is the square root times a slowly oscillating factor. For
   `0 < θ <= 1`, small `y > 0` and small `v >= 0`, one discounted transition over a gap `v y²` keeps at
   least the fraction `1 - (1/8 + 3θ²/2) v` of its value at `y` (`osc_contract` [OscContract]).
2. In a short time window before a good time, the loss `lossN n` that remains with `n` more dates
   dominates `C_n` times every `osc θ a` with `a` in a range of scales (`WindowData.window`
   [LowerWindow]). A short gap is handled by step 1. A long gap costs too much, by `long_gap`. Stopping
   costs the excess, by `stop_now`. These correspond to 6.3 and 6.2.
3. From the window back to time `0` the loss dominates a nonnegative multiple of `heatPhi`, a heat kernel
   cut off below (`lossN_ge_heatPhi` [LowerWindow]). It corresponds to the event `E` that the path comes close to
   the boundary.
4. For `κ` slightly above `1/sqrt 8` and a suitable `M`, `exists_lower_constants` [LowerConst] gives what is
   needed of the factors `exp(-κ sqrt(n + M))`. The constants are `C_n = c₃ w² / (k + M) exp(-κ sqrt(n + M))`, and
   `windowData_of` [LowerData] shows that they satisfy the conditions. This gives `lossN_lower_rate` [LowerFinal], and `adaptLoss_lower` and `dates_lower`
   [Rates].

In detail, with `y` the distance to the boundary at the good time:

| step | Lean |
|---|---|
| 6.1, the event `E`, the change of measure, the clock and the transfer inequality (6.1) | replaced: `osc_contract` [OscContract] bounds from below the discounted transition, with its drift, of the test function over one short gap near the boundary, and `lossN_ge_heatPhi` [LowerWindow] carries the lower bound for the loss from the window back to time `0` |
| 6.2, exercise before the end of the scenario | replaced: `WindowData.stop_now` [LowerWindow] shows that in the window the excess at exercise is at least `C_n` times the test function, and `lossN_ge_of_data` [LowerFinal] treats exercise before the window |
| 6.3, checkpoints, long gaps and (6.2) | replaced: `WindowData.long_gap` [LowerWindow] shows that in the window a gap `h >= ξ_n y²` costs at least `C_n` times the test function |
| 6.4, the modulus of continuity (6.3) | replaced: `WindowData.step` [LowerWindow] applies the bound of `osc_contract` to each gap `h <= ξ_n y²`, and no estimate along a path is made |
| 6.5, the good path, the integral over the clock and the count | replaced: `WindowData.window` [LowerWindow] is an induction over the number of further dates, and `lossN_lower_rate` [LowerFinal] and `dates_lower` [Rates] turn it into the count |

Lean does not prove the replaced statements themselves. It proves Proposition 4, for which they are used,
in full by this other route.

### Section 7, parts (c) and (f)

| step | Lean |
|---|---|
| the uniform limit | `rate_uniform` [RateLimit] |
| for each fixed `k >= 2`, `D_k -> 0` at both ends | `tendsto_adaptLoss_boundary`, `tendsto_adaptLoss_atTop` [RateLimit] |
| the failure of uniformity | `not_rate_uniform` [RateLimit] |
| `inf_J D_k > 0` for each `k` | `adaptLoss_lower` [Rates], an explicit positive lower bound for every `k >= 1` |
| `N(eps) = (8 + o(1)) log²(1/eps)` | `dates_uniform` [DatesCount] |

Since `adaptLoss_lower` holds for every `k >= 1`, the continuity of `D_k` in the price is not needed.

### Section 8, part (g)

| step | Lean |
|---|---|
| `P_k <= r K T / k` with equal gaps | `presetLoss_le_div` [PresetBounds] |
| `P_k >= c / k` for every choice of dates | `exists_preset_lower` [PresetLower], `exists_presetLoss_ge` [PresetBounds] |
| the number of dates, `c/(eps K) <= min{k : P_k <= eps K} <= ceil(rT/eps)` | replaced: `preset_order` [Main] proves `c'/eps <= min{k : P_k <= eps K} <= C'/eps` for `0 < eps < 1` and a price in the continuation region, with constants `c', C' > 0` that are not made explicit |
| part (g) | `preset_order` [Main] |

For the upper bound, equal gaps lose at most `r K` times one gap by induction on the number of dates
(`val_le_Pre_replicate` [PresetValue]). For the lower bound the written proof splits into the events
`E_1`, `E_2`, `E_3` and `N`. Lean gives a gap `h >= hs` that starts at a time to go at least `t₀` the term `h`
times the positive part of a shifted heat kernel, and every other gap the term `0` (`gapTerm`, `gapSum`
[PresetValue]). A positive multiple of the sum of the terms is at most the loss (`gapSum_le_loss`
[PresetValue]). The sum is at least a multiple of the length of a fixed time interval minus `hs` for each
gap (`le_gapSum` [PresetLower]).

## The hypotheses can be satisfied

Mathlib defines Brownian motion but does not construct one. `isBrownianReal_brownPath`
[BrownianExists] builds one by the Lévy-Ciesielski series, and `Sanity.lean` uses it for the
witnesses.
