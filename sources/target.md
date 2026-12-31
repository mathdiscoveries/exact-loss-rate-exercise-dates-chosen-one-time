# Exercise dates chosen one at a time for a Black-Scholes put: when k dates lose nothing, and the exact rate when they do

## Setting

Fix real r (any sign) and sigma, K, T, S_0 > 0. On a probability space with a standard Brownian motion B and its usual augmented natural filtration (F_t)_{0<=t<=T}, let dS = rS dt + sigma S dB with deterministic S_0 (no dividends, q = 0). Put g(s) = (K-s)^+ and log = natural logarithm. "The contract" means (r, sigma, K, T).

- **American value.** A = sup E[e^{-r tau} g(S_tau)] over all stopping times tau with values in [0,T].
- **Adaptive schedules.** For k >= 1 a *k-date adaptive schedule* is a sequence of stopping times 0 <= tau_1 <= tau_2 <= ... <= tau_k = T such that tau_1 is deterministic and tau_{i+1} is F_{tau_i}-measurable for 1 <= i < k. Thus the first date is fixed at inception, each next date is fixed at the current one from everything observed so far (including the price path between dates), and T is always the last date. Dates may coincide, so on each path there are at most k distinct dates, T included. The date 0 is allowed and is counted.
- **Exercise.** An *exercise time* for the schedule is a stopping time theta with theta in {tau_1,...,tau_k} almost surely. Its value is E[e^{-r theta} g(S_theta)] and its *loss* is A minus this value. (The payoff is >= 0, so exercising at T is never worse than not exercising.)
- **Markov policies.** A schedule with an exercise time is a *Markov policy* if, for each i < k, the next date tau_{i+1} and the decision whether to exercise at tau_i (if this has not been done before) are Borel functions of (tau_i, S_{tau_i}). The functions may depend on i and k.
- **Preset schedules.** These are the adaptive schedules in which all tau_i are deterministic. Their sets of distinct dates range over all subsets of [0,T] with at most k elements containing T.
- **Losses.** D_k = A - (supremum of the value over all k-date adaptive schedules and all their exercise times). P_k = A - (the same supremum over preset schedules). D_k and P_k depend on S_0; we write D_k(S_0) when needed. Clearly 0 <= D_k <= P_k.

For r > 0 let b:[0,T) -> (0,K) be the optimal exercise boundary of the American put. Then A = g(S_0) holds if and only if S_0 <= b(0). The set of S_0 with A > g(S_0), namely (b(0), infinity), is called the *strict continuation region* (at inception).

## Theorem

**(a) Classification.**

1. k = 1: the only schedule is {T}, both values are the European put value, and D_1 = P_1. This number is 0 if and only if r <= 0.
2. k >= 2: D_k = P_k = 0 if r <= 0 or A = g(S_0). In every other case, that is if r > 0 and A > g(S_0), one has 0 < D_k <= P_k.

Hence, for every k >= 2, each of the statements D_k = 0 and P_k = 0 is equivalent to "r <= 0 or A = g(S_0)".

*(Credit: the facts that early exercise has no value for r <= 0, and that the American put is worth more than the European one exactly when r > 0, are published and are not claimed as new. See J. Healy, "Pricing American options under negative rates", arXiv:2109.15157, Proposition 2 (no early exercise when r <= 0 and r <= q), and C. Albanese and G. Campolieti, "Advanced Derivatives Pricing and Risk Management", Elsevier, ISBN 9780120476824, Chapter 1 "Pricing Theory", p. 96, Proposition, part (ii). These cover the case r <= 0 for all k, and the case k = 1.)*

**(b) Optimal policies exist and are Markov.** For every real r and every k >= 1 the supremum defining D_k is attained, by a Markov policy. So full knowledge of the price history does not improve on knowledge of the date, the price and the number of dates left.

**(c) Exact rate of the adaptive loss.** Let r > 0. For every contract and every nonempty compact subset J of the strict continuation region (b(0), infinity),

  lim_{k->infinity} sup_{S_0 in J} | k^{-1/2} log( K / D_k(S_0) ) - 1/sqrt(8) | = 0.

That is, D_k = K exp( -(1+o(1)) sqrt(k/8) ). The constant does not depend on r, sigma, K, T or S_0. Uniformity cannot be extended to the whole region: for each fixed k >= 2, D_k(S_0) -> 0 as S_0 decreases to b(0) and as S_0 -> infinity.

**(d) Lower bound for every schedule.** Let r > 0, let J be as in (c), and let 0 < delta < 1. There is Lambda_0, depending only on the contract, J and delta, such that for all S_0 in J, all k >= 1 and all Lambda >= Lambda_0: if some k-date adaptive schedule with some exercise time has loss at most K e^{-Lambda}, then k >= (8-delta) Lambda^2.

**(e) An explicit rule attains the rate.** Let r > 0, put b(T) = K and Y_t = sigma^{-1} log(S_t/b(t)). For zeta in (0,1/8] and x in (0,1) consider this step at a time t < T with Y_t = y > 0: the next date is t+h, where h is the largest number in [0, min(T-t, x y^2)] with

  sigma^{-1} log( b(t+h)/b(t) ) <= zeta y.

Take k >= 2. Start at time 0 with Y_0 > 0 (time 0 is not itself used as a date), produce dates tau_1, ..., tau_{k-1} by this step, and put tau_k = T. Exercise at the first of tau_1,...,tau_{k-1} at which Y <= 0; if there is none, exercise at tau_{k-1}. Once a date equals T, or Y <= 0 at a date, all later dates are put at T. For every eps in (0,1) there are zeta and a sequence x_1, x_2, ... in (0,1), depending only on eps and the contract, such that, if x = x_n is used when n of the dates tau_1,...,tau_{k-1} remain to be fixed, then for every compact J in (b(0), infinity) the loss of this Markov policy is at most K exp( -(1-eps) sqrt(k/8) ) for all S_0 in J and all k >= k_0(eps, J, contract).

**(f) Dates needed for a given accuracy.** Let r > 0 and A > g(S_0). For 0 < eps < 1 let N(eps) be the least k with D_k <= eps K. Then N(eps) is finite and

  lim_{eps -> 0} N(eps) / log^2(1/eps) = 8,

uniformly for S_0 in compact subsets of (b(0), infinity).

**(g) Benchmark: dates fixed in advance.** Let r > 0 and A > g(S_0). There is c > 0, depending on the contract and S_0, such that c/k <= P_k <= rKT/k for every k >= 1. So the least number of preset dates with P_k <= eps K is of exact order 1/eps, against (8+o(1)) log^2(1/eps) dates chosen one at a time.

Parts (c)-(f), and the strict inequality 0 < D_k for k >= 2, are the main content; (b) is a dynamic-programming statement needed for them. Part (g) is an order bound included for comparison.

## Not claimed

No value of lim k P_k is claimed, nor any statement about which preset calendars are optimal. No remainder term is given in (c).
