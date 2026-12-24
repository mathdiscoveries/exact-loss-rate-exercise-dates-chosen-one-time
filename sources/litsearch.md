# Prior work

What earlier work covers, and how it differs from `target.md`. The search was made on 2026-12-23 in
arXiv, DataCite, OEIS and the open web. Two scholarly indexes were not available. Unindexed notes,
private manuscripts and print-only books were not searched.

## Results used or credited

- **No early exercise for `r <= 0`.** J. Healy, "Pricing American options under negative rates",
  arXiv:2109.15157, Proposition 2: it is never optimal to exercise an American put early when
  `r <= 0` and `r <= q`. With `q = 0` this is the branch `r <= 0` of part (a).
- **The American put is worth more than the European one exactly when `r > 0`.** C. Albanese and
  G. Campolieti, "Advanced Derivatives Pricing and Risk Management", Elsevier,
  ISBN 9780120476824, Chapter 1 "Pricing Theory", p. 96, Proposition, part (ii). This is the case
  `k = 1` of part (a).
- **The exercise boundary.** S. D. Jacka (1991), and G. Peskir and A. Shiryaev, "Optimal Stopping
  and Free-Boundary Problems", section 25. Smoothness of the boundary: X. Chen and J. Chadam, SIAM
  J. Math. Anal. 38 (2007), and E. Bayraktar and H. Xing, SIAM J. Math. Anal. 41 (2009).
- **The early exercise premium formula.** I. J. Kim (1990), S. D. Jacka (1991), and P. Carr,
  R. Jarrow and R. Myneni (1992).

## Related work

| source | title | what it covers |
|---|---|---|
| arXiv:2109.15157 | Pricing American options under negative rates | Prop. 2 “It is never optimal to early-exercise an American put option” under “r ≤ 0 ,r ≤ q”. Setting q=0 covers the nonpositive branch only. |
| https://booksite.elsevier.com/samplechapters/9780120476824/9780120476824.PDF#page=106 | Pricing Theory, Chapter 1 | PDF p.106 “the American put with zero interest rate is never exercised before maturity.” Only r=0 here. |
| https://people.maths.ox.ac.uk/howison/papers/discbermudan.pdf | A matched asymptotic expansions approach to continuity corrections for discretely sampled options. Part 2: Bermudan options | p.1 “a specified set of equally spaced dates” excludes optimizing the spacing. |
| arXiv:math/0505241 | On the convergence from discrete to continuous time in an optimal stopping problem | Abstract “the discrete grid {nh:n=0,1,2,...,∞}” has infinite horizon and fixed mesh. |
| doi:10.1239/aap/1189518637 | Corrected random walk approximations to free boundary problems in optimal stopping | Cambridge abstract “Corrected random walk approximations to continuous-time optimal stopping boundaries for Brownian motion” concerns boundary corrections. |
| doi:10.3390/math13020213 | Convergence Speed of Bermudan, Randomized Bermudan, and Canadian Options | §3 “fixed times kT/n” and Corollary 1 “B_{t,T}h(x,v)=A_{t,T}h(x,v)+O(n^{-1})” (notation transcribed). Grid upper bound only. |
| arXiv:1705.06567 | Controlling the time discretization bias for the supremum of Brownian Motion | Abstract “estimating the threshold crossing probability” for a Brownian maximum, not discounted stopping regret. |
| arXiv:2612.16690 | Erlangization of Exercise Opportunities in Optimal Stopping | Abstract “The waiting times between these opportunities are taken to be independent and Erlang-distributed.” Exogenous clock. |
| https://demonstrations.wolfram.com/MaximizingABermudanPutWithASingleEarlyExerciseTemporalPoint/ | Maximizing a Bermudan Put with a Single Early-Exercise Temporal Point | Caption “a Bermudan put with a single early-exercise temporal point” fixes k=2. |
| arXiv:2503.18779 | Asymptotics of the quantization problem on metric measure spaces | Abstract “the error of approximation is measured with respect to the Wasserstein distance.” No identification of stopping loss with this distortion. |
| arXiv:1212.4717 | Quickest Detection with Discretely Controlled Observations | Abstract “must adaptively decide his observation strategy to minimize detection delay and the probability of false alarm.” §6 studies a change detector. |
| https://ideas.repec.org/a/bla/jfinan/v47y1992i2p809-16.html | A Simple and Numerically Efficient Valuation Method for American Puts Using a Modified Geske-Johnson Approach | Abstract “uses optimal placement of exercise points” and “accurate values using nothing more than bivariate normals.” Small fixed calendars. |
| https://demonstrations.wolfram.com/MaximizingABermudanPutWithTwoEarlyExerciseTemporalPoints/ | Maximizing a Bermudan Put with Two Early-Exercise Temporal Points | Caption “find the two early-exercise time points at which the payoff function of the option is maximized” is a joint optimization. |
| https://demonstrations.wolfram.com/PricingAmericanOptionsWithTheTwoAndThreePointMaximumMethods/ | Pricing American Options with the Two- and Three-Point Maximum Methods | Caption “The red dot represents the optimal early exercise temporal point, which maximizes the value of the Bermudan option” illustrates small grids. |
| doi:10.1080/07474946.2018.1427973 | Sequential testing of a Wiener process with costly observations | “whether to stop or to continue at a given observation time” in costly sequential testing, with a different risk. |
| https://www.mdpi.com/2227-7390/14/24/4576 | Adaptive Time Stepping and Dynamic Penalty for American Put Options Under the Bates Model | “The spatial grid is kept fixed, while the time-step size and penalty parameter are adjusted dynamically” for PDE computation. |
| arXiv:2606.17545v1 | Continuous-time Optimal Stopping through Deep Reinforcement Learning | “We moreover design an adaptive sampling strategy that gradually concentrates training effort near the stopping boundary.” Training samples. |
| arXiv:1905.13407v2 | A simple and efficient numerical method for pricing discretely monitored early-exercise options | “The method is based on a quadrature technique” for discretely monitored contracts. |
| arXiv:1909.07319v1 | An SFP--FCC Method for Pricing and Hedging Early-exercise Options under Lévy Processes | “pricing/hedging early-exercise options” via “Filon--Clenshaw--Curtis (FCC) rules” concerns numerical valuation. |
| doi:10.5281/zenodo.1041909 | Analysis Of Derivatives – A Case Study | “Derivatives are the products whose value is derived from the value of one or more basic variables” general derivatives overview. |
| arXiv:1901.04884 | Optimistic optimization of a Brownian | Thm 1 “E[Nε] ≤ c log²(1/ε)” for locating the path maximum with high probability. Expected evaluation count only. |
| arXiv:1601.01276 | Adaptive Approximation of the Minimum of Brownian Motion | §2 “The next function evaluation is then made at the midpoint” inside a previously sampled interval. Thm 1 concerns minimum estimation. |
| https://www.diva-portal.org/smash/get/diva2%3A1241503/FULLTEXT01.pdf | Optimal Stopping with Discrete Costly Observations | Abstract “each of these observations comes with a constant cost.” Costly random observations. |
| https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/disorder-detection-with-costly-observations/982D0805ECB8C6827BE2FC1700E592D7 | Disorder detection with costly observations | Abstract “a stopping time corresponding to the declaration of disorder.” Different loss. |
| https://www.sciencedirect.com/science/article/abs/pii/S0167715217303747 | American options under periodic exercise opportunities | Abstract “perpetual American call/put option where exercise opportunities arrive only periodically.” Independent exponential intervals. |

## How the closest results differ

- Howison, and the works on discrete grids and corrected random walks, fix the spacing of the dates.
  They concern losses of order `1/k`.
- "Convergence Speed of Bermudan, Randomized Bermudan, and Canadian Options", Corollary 1, gives an
  upper bound for equally spaced dates. It gives no lower bound for every choice of `k` dates.
- Work on the maximum or minimum of Brownian motion with adaptive sampling (arXiv:1901.04884,
  arXiv:1601.01276) may subdivide past intervals. Its objective is not the loss of a stopping rule.
- Quickest detection with a limited number of observations (arXiv:1212.4717) lets observation times
  depend on the past, but its risk is a detection delay and a false-alarm probability.
- No source found gives the rate `exp(-(1+o(1)) sqrt(k/8))` or a matching lower bound.
