# Black-Scholes puts with k exercise dates chosen one at a time: zero-loss cases and the exact exponential rate (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

An American put lets its holder sell a stock at price `K` at any time up to expiry `T`. Suppose it may
be exercised only at `k` dates, the expiry included, and that each next date is picked at the current
one from what has been observed. How much is lost?

The model is Black-Scholes with a constant real rate `r`, volatility `σ > 0`, no dividends, `K, T > 0`
and a deterministic starting price `s > 0`. The first date is deterministic. The dates may coincide,
and the dates `0` and `T` are counted. Two losses are studied:

- `D_k(s)` is the American value minus the best value over all schedules of `k` dates chosen one at a
  time and all their exercise times.
- `P_k(s)` is the same for `k` dates fixed in advance.

*Waiting is strictly better at `s`* means that the American value at `s` is strictly larger than the
payoff `(K - s)^+` of immediate exercise. For `r > 0` this holds exactly for `s > b(0)`, where `b` is the
exercise boundary.

## Scope and Verified Claims

Lean proves all **9 of 9** compared theorems, those listed in `comparator.json`. They are stated in
`Challenge.lean` and exported by `Solution.lean`. No published result is assumed. There is no `sorry`
outside `Challenge.lean` and no `native_decide`. `BlackScholesAmericanPutSharpCalendar/Verify.lean` prints the
axioms of 590 public theorems, of which 89 are witnesses and tests in `Sanity.lean`. Only `propext`,
`Classical.choice` and `Quot.sound` occur.

1. `adaptive_calendar_loss`: For every real r and all sigma, K, T > 0. For k >= 2 and every price s > 0, the least loss D_k(s) with k dates chosen one at a time is 0 if and only if r <= 0 or the American value equals the payoff of immediate exercise. If r > 0, then log(K / D_k(s)) / sqrt(k) tends to 1 / sqrt(8) as k tends to infinity, uniformly on every compact set of prices s > 0 at which the American value is strictly larger than the payoff. If r > 0 and s > 0 is such a price, there are c, C > 0 with c / k <= P_k(s) <= C / k for every k >= 1, where P_k is the least loss with k dates fixed in advance.
2. `exercise_boundary`: For r, sigma, K, T > 0 the exercise boundary b satisfies 0 < b(t) < K for t < T and b(T) = K, and is nondecreasing and continuous on [0, T]. For t < T and x > 0 the American value at time t and price x equals the payoff if and only if x <= b(t). The prices at which waiting is strictly better at time 0 are those above b(0).
3. `zero_loss_classification`: For every real r and all sigma, K, T, s > 0. For k = 1 the only schedule is the expiry alone, D_1 and P_1 are both the American value minus the value of exercise at T, and this is 0 if and only if r <= 0. For k >= 1, 0 <= D_k <= P_k. For k >= 2, each of D_k = 0 and P_k = 0 holds if and only if r <= 0 or the American value equals the payoff, and 0 < D_k <= P_k if r > 0 and the American value is strictly larger than the payoff.
4. `markov_policy_optimal`: For every real r, all sigma, K, T, s > 0 and every k >= 1, some k-date adaptive schedule with an exercise time attains the best value. It is a Markov policy: each next date and each decision to exercise is a Borel function of the current date and price, which may depend on k and on the index of the date.
5. `adaptive_rate`: For r, sigma, K, T > 0. On every compact set of starting prices s > 0 at which the American value is strictly larger than the payoff, log(K / D_k(s)) / sqrt(k) tends to 1 / sqrt(8) uniformly as k tends to infinity. The convergence is not uniform on the set of all such prices. For each fixed k >= 2, D_k(s) tends to 0 as s decreases to b(0) and as s tends to infinity.
6. `schedule_lower_bound`: For r, sigma, K, T > 0, a compact set J and 0 < delta < 1 there is L_0, depending only on r, sigma, K, T, J and delta, with this property for every Brownian motion, if every price in J is positive and has an American value strictly larger than the payoff. If s is in J, k >= 1 and L >= L_0, and some k-date adaptive schedule with some exercise time loses at most K e^(-L), then k >= (8 - delta) L^2.
7. `explicit_rule_attains_rate`: For r, sigma, K, T > 0 and 0 < eps < 1 there are zeta in (0, 1/8] and a sequence in (0, 1), depending only on r, sigma, K, T and eps, that define an explicit rule for the next date. At every time t < T and scaled distance y > 0 from the boundary the set of allowed gaps has a largest element. For k >= 2 the rule has dates tau_1, ..., tau_k = T. It exercises at the first of tau_1, ..., tau_{k-1} at which the price is at or below the exercise boundary, and at tau_{k-1} if there is none. For every compact set J of positive starting prices at which the American value is strictly larger than the payoff, every s in J and every k >= 2, the rule gives an adaptive schedule and an exercise time that form a Markov policy. There is k_0, depending only on r, sigma, K, T, eps and J, such that for k >= k_0 it loses at most K exp(-(1 - eps) sqrt(k/8)).
8. `dates_needed`: For r, sigma, K, T > 0 and s > 0 with American value strictly larger than the payoff. For every 0 < eps < 1 some k >= 1 has D_k(s) <= eps K. The least such k divided by log^2(1/eps) tends to 8 as eps decreases to 0, uniformly on compact sets of such prices.
9. `preset_order`: For r, sigma, K, T, s > 0 there are c, c', C' > 0, depending only on these numbers, such that for every Brownian motion for which the American value at s is strictly larger than the payoff, c / k <= P_k(s) <= r K T / k for every k >= 1. For every 0 < eps < 1 some k >= 1 has P_k(s) <= eps K, and the least such k lies between c' / eps and C' / eps.

No limit of `k P_k` and no remainder term in the rate is claimed. In `zero_loss_classification`, the case
`r ≤ 0` and the case `k = 1` are published. They are proved here and are not claimed as new.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: the statements, the export of the proofs, and the
  comparator configuration. The definitions of `Challenge.lean` are repeated in `Defs.lean`.
- `BlackScholesAmericanPutSharpCalendar/Main.lean`: the nine theorems.
- `Kernel`, `Dynamic`, `Value`, `Cost`, `CostLower`, `Boundary`, `Argmax`, `Far`: the Gaussian transition, dynamic
  programming, the American value and the exercise boundary.
- `Past`, `MarkovStep`, `StoppedStep`, `Compare`, `Policy`, `BestAdaptive`, `AmericanValue`, `Translate`:
  stopping times, the Markov property and the link between schedules and dynamic programming.
- `Gauss`, `RootMoment`, `StepConst`, `UpperStep`, `UpperContract`, `RuleConst`, `RuleGap`, `RuleValue`, `RuleRecursion`: the explicit
  rule and its loss.
- `OscTaylor`, `OscTest`, `OscContract`, `HeatKernel`, `LowerWindow`, `LowerConst`, `LowerRate`, `LowerParts`,
  `LowerData`, `LowerFinal`: the lower bound for every schedule.
- `PresetValue`, `PresetTerms`, `PresetLower`, `PresetBounds`: dates fixed in advance.
- `Rates`, `RateLimit`, `DatesCount`: the limits.
- `Calendar`, `NextDate`, `ZeroOne`, `WrittenBounds`: further lemmas of the written proof.
- `BridgeSeries`, `GaussianLimit`, `BrownianExists`: a construction of Brownian motion, which Mathlib defines
  but does not construct.
- `ModelBasics`, `Sanity`, `Verify`: first facts, witnesses and tests, and the axioms.
- `sources/`: the written statement and proof, and how the Lean proof differs from it.

## Prior Work and Antecedents

- **J. Healy**, *"Pricing American options under negative rates"* (https://arxiv.org/abs/2109.15157, Proposition 2). No early exercise when r <= 0 and r <= q. With q = 0 and r <= 0, Lean independently proves that waiting until expiry is optimal (american_eq_expiry). This gives presetLoss_eq_zero_of_nonpos and the nonpositive-rate case of zero_loss_classification.
- **C. Albanese and G. Campolieti**, *"Advanced Derivatives Pricing and Risk Management"* (ISBN 9780120476824, Chapter 1, Pricing Theory, p. 96, Proposition, part (ii)). The American put is worth more than the European one exactly when r > 0. This is the case k = 1 of zero_loss_classification, which Lean proves again and does not assume.
- **G. Peskir and A. Shiryaev**, *"Optimal Stopping and Free-Boundary Problems"* (Peskir-Shiryaev, section 25). The exercise boundary of the American put. For r > 0, Lean proves the facts it needs again, by another argument: exercise_boundary, with val_eq_pay_iff, continuous_bd and antitone_bd.
- **Howison**, *"A matched asymptotic expansions approach to continuity corrections for discretely sampled options. Part 2: Bermudan options"* (https://people.maths.ox.ac.uk/howison/papers/discbermudan.pdf, Section 3.4). Equally spaced exercise dates, with losses of order 1/k.
- **Dupuis and Wang**, *"On the convergence from discrete to continuous time in an optimal stopping problem"* (https://arxiv.org/abs/math/0505241). Regular grids of dates with infinite horizon.
- **B. Brown, M. Griebel, F. Y. Kuo and I. H. Sloan** (2023), *"On the expected uniform error of Brownian motion approximated by the Lévy-Ciesielski construction"* (arXiv:1706.00915, Sections 1 and 2). Equation (1.1) is the Lévy-Ciesielski series on [0, 1], with independent standard normal coefficients on triangle functions. Section 1 states that it converges uniformly to Brownian motion almost surely and names Lévy (1948) and Ciesielski (1961) as original works. Section 2 proves the uniform convergence: at each time at most one term of a level is nonzero, and the largest terms of the levels are summable. BrownianExists.lean uses the series without its linear term, which gives a Brownian bridge, and the same estimate, with a fourth-moment bound in place of the Borel-Cantelli lemma (ae_tame, abs_level_le). It also proves the covariance and changes time to reach all t >= 0. The witnesses in Sanity.lean use brownPath under coefMeasure. The theorem isBrownianReal_brownPath proves that this process is a Brownian motion.
- **E. Bayraktar and R. Kravitz** (2012), *"Quickest Detection with Discretely Controlled Observations"* (arXiv:1212.4717). Observation times may depend on the past. The risk is a detection delay and a false-alarm probability. Proposition 2.3 and Lemma 2.1 give the jump-operator recursion and the measurable first optimal delay, the method behind markov_policy_optimal, used here with a finite expiry and no cost (Dyn, measurable_bestFrac).
- **Y. Wang** (2018), *"Optimal Stopping with Discrete Costly Observations"* (https://www.diva-portal.org/smash/get/diva2:1241503/FULLTEXT01.pdf). Theorems 2.3.13 and 2.4.1. The same recursion for a perpetual American put with at most n observations, each at a positive cost. There is no expiry and no loss rate against American exercise. markov_policy_optimal uses the recursion with a finite expiry and no cost.
- **E. Bayraktar, E. Ekström and J. Guo** (2022), *"Disorder detection with costly observations"* (doi:10.1017/jpr.2021.63, arXiv:2002.00930). Propositions 2.3 and 2.5. The recursion with an attained and measurable first optimal delay, for detecting a change. markov_policy_optimal uses both for the put.
- **J. M. Calvin, M. Hefter and A. Herzwurm** (2017), *"Adaptive Approximation of the Minimum of Brownian Motion"* (arXiv:1601.01276). Adaptive sampling of a Brownian path to estimate its minimum.
- **K. Bisewski, D. Crommelin and M. Mandjes** (2017), *"Controlling the time discretization bias for the supremum of Brownian Motion"* (arXiv:1705.06567). Threshold crossing probabilities for a Brownian maximum.
- **J.-B. Grill, M. Valko and R. Munos** (2019), *"Optimistic optimization of a Brownian"* (arXiv:1901.04884). Locating the maximum of a Brownian path with high probability.
- **M. Huang and G. Luo** (2019), *"A simple and efficient numerical method for pricing discretely monitored early-exercise options"* (arXiv:1905.13407). A quadrature method for discretely monitored contracts.
- **T. L. Chan** (2019), *"An SFP--FCC Method for Pricing and Hedging Early-exercise Options under Lévy Processes"* (arXiv:1909.07319). Numerical valuation of early-exercise options.
- **A. D. Aydin** (2025), *"Asymptotics of the quantization problem on metric measure spaces"* (arXiv:2503.18779). Approximation error in the Wasserstein distance.
- **C. Borsa and M. Ludkovski** (2026), *"Continuous-time Optimal Stopping through Deep Reinforcement Learning"* (arXiv:2606.17545). Training samples concentrated near the stopping boundary.
- **H. Dyrssen and E. Ekström** (2018), *"Sequential testing of a Wiener process with costly observations"* (doi:10.1080/07474946.2018.1427973). Sequential testing in which each observation has a cost. Theorem 3.1 is the same recursion, used here without the cost in markov_policy_optimal.
- **J. A. Dekker, R. J. A. Laeven, J. G. M. Schoenmakers and M. H. Vellekoop** (2026), *"Optimal Stopping with Randomly Arriving Stopping Opportunities"* (arXiv:2311.11098). Exercise opportunities that arrive at random.
- **D. Hobson and M. Zeng** (2019), *"Constrained Optimal Stopping, Liquidity and Effort"* (arXiv:1901.07270). Poisson opportunities whose rate is chosen at a cost.
- **T. L. Lai, Y. C. Yao and F. AitSahlia** (2007), *"Corrected random walk approximations to free boundary problems in optimal stopping"* (doi:10.1239/aap/1189518637). Corrections between discrete and continuous stopping boundaries.
- **G. Leduc** (2025), *"Convergence Speed of Bermudan, Randomized Bermudan, and Canadian Options"* (doi:10.3390/math13020213). Corollary 1 is an upper bound of order 1/n for n equally spaced dates. For the put with r >= 0, presetLoss_le_div proves P_k <= r K T / k for every k >= 1 by using equally spaced dates. preset_order uses this bound for r > 0.
- **D. S. Bunch and H. Johnson** (1992), *"A simple and numerically efficient valuation method for American puts using a modified Geske-Johnson approach"* (https://ideas.repec.org/a/bla/jfinan/v47y1992i2p809-16.html). Choosing exercise times in a numerical approximation.
- **G. Peskir** (2005), *"On the American Option Problem"* (doi:10.1111/j.0960-1627.2005.00214.x). Early exercise premium representation and an integral equation for the boundary.
- **X. Chen and H. Cheng** (2012), *"Regularity of the free boundary for the American put option"* (10.3934/dcdsb.2012.17.1751). Boundary regularity away from expiry.
- **A. Pascucci** (2009), *"A short course on American options"* (doi:10.6092/unibo/amsacta/2548). Theorem 4.45, Proposition 4.47, Lemma 4.49 and equation (4.86). Optimal exercise, shape of the value and early exercise premium. For r >= 0 and a fixed stock price, val_mono shows that the value is nonincreasing as calendar time passes. The Lean proof does not use the premium formula.
- **P. Carr, R. Jarrow and R. Myneni** (1992), *"Alternative Characterizations of American Put Options"* (doi:10.1111/j.1467-9965.1992.tb00040.x, page 3 of the [authors' version](https://engineering.nyu.edu/sites/default/files/2019-01/CarrMathFinanceApr92-a.pdf)). The boundary is smooth and nondecreasing and ends at the strike. For r > 0, exercise_boundary proves again that it is continuous and nondecreasing and ends at the strike. Lean does not prove or use smoothness.

Note on the dated search log: `sources/litsearch.md` (lines 54–55) is kept as recorded on 2026-12-23 and groups Howison, discrete-grid studies and corrected random walk approximations under losses of order `1/k`. More precisely, Howison treats a fixed-horizon equidistant mesh of order `1/k`, Dupuis and Wang study a perpetual (infinite-horizon) mesh `h`, and Lai, Yao and AitSahlia study boundary corrections; the latter studies do not all use a finite budget `k`.

## Verification

```sh
lake build BlackScholesAmericanPutSharpCalendar Challenge Solution
lake env lean BlackScholesAmericanPutSharpCalendar/Verify.lean
```

Result page: https://mathdiscoveries.org/results/exact-loss-rate-exercise-dates-chosen-one-time

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
