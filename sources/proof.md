# Proof

Notation is that of `target.md`. Phi is the standard normal distribution function. C, C', c, c_1, c_2, ... are positive constants that do not depend on k; C and c may change from line to line. inf of the empty set is infinity.

Section 1 treats r <= 0. Section 2 proves (b). Section 3 collects facts for r > 0. Section 4 completes (a). Section 5 proves (e) and the upper bound on D_k. Section 6 proves (d). Section 7 deduces (c) and (f). Section 8 proves (g).

**Preliminaries on schedules.** Let (tau_i) be a k-date adaptive schedule.

* Repeating the last date T turns a k-date schedule into a (k+1)-date one, so D_k and P_k are nonincreasing in k. Preset schedules are adaptive, so 0 <= D_k <= P_k.
* Every finite subset of [0,T] containing T with at most k elements gives a preset schedule by sorting and padding with T. Every preset schedule has the same exercise opportunities as one of these schedules. Its repetitions may occur at any date.
* Let theta be an exercise time. As {theta=tau_i} and {theta>tau_i} belong to F_{tau_i}, the decision to exercise at tau_i is known at tau_i. On {theta>tau_i} we have i<k and theta>=tau_{i+1}, because theta takes only the values tau_1,...,tau_k.
* F_0 is trivial up to null sets, so tau_{i+1} is a.s. constant on any event {tau_i=0} of probability 1.

## 1. The case r <= 0 (published; proof included for completeness)

Let r <= 0. M_t=e^{-rt}S_t is a martingale and e^{-rt}g(S_t)=(e^{-rt}K-M_t)^+. For u<=t, conditional Jensen and e^{-rt}>=e^{-ru} give

 E[e^{-rt}g(S_t)|F_u] >= (e^{-rt}K-M_u)^+ >= (e^{-ru}K-M_u)^+ = e^{-ru}g(S_u).

So the discounted payoff is a bounded submartingale. By optional stopping no stopping time beats T, so A is the European value. T belongs to every schedule, so D_k=P_k=0 for every k>=1. This is the published fact credited in `target.md` (Healy, Proposition 2; Albanese-Campolieti, Chapter 1, p. 96).

## 2. An optimal Markov policy exists: proof of (b)

Here r is any real number. Let N be a standard normal variable. For t in [0,T], q in [0,1], s>0 put h=q(T-t). Define U_1(t,s)=max(g(s), E[e^{-r(T-t)}g(s e^{(r-sigma^2/2)(T-t)+sigma sqrt(T-t) N})]) and, for m>=2,

 Pi_m(t,q,s)=E[e^{-rh}U_{m-1}(t+h, s e^{(r-sigma^2/2)h+sigma sqrt(h) N})], U_m(t,s)=max(g(s), max_{0<=q<=1}Pi_m(t,q,s)).

U_m is the value at a date t, at price s, when m dates after t are still allowed (T being the last).

*Regularity.* By induction U_m is continuous on [0,T]x(0,infinity), with 0<=U_m<=Ke^{|r|T}: if U_{m-1} is, then Pi_m is continuous by dominated convergence, and so is its maximum over the compact set [0,1]. (The bound: e^{-rt}U_m(t,s) is at most sup of e^{-ru}K over u in [t,T], by induction, and so U_m<=Ke^{|r|(T-t)}.) Also U_m(T,s)=g(s). Let q_m(t,s) be the smallest maximiser of Pi_m(t,.,s), and q_1=1. For a in [0,1], {q_m<=a}={max_{[0,a]}Pi_m=max_{[0,1]}Pi_m} is closed, since both sides are continuous in (t,s). So q_m is Borel.

*Upper bound for all schedules.* Let (tau_i) be a k-date adaptive schedule and theta an exercise time. Put U_0(T,.)=g. We claim, for i=k,k-1,...,1,

(2.1) E[e^{-r(theta-tau_i)}g(S_theta)|F_{tau_i}] <= U_{k-i}(tau_i,S_{tau_i}) on {theta>=tau_i}.

For i=k, theta=tau_k=T there. Let i<k. On {theta=tau_i} the left side is g(S_{tau_i}). On {theta>tau_i} we have theta>=tau_{i+1}. If i=k-1, then theta=T and the left side is the European value, which is at most U_1. If i<k-1, the claim for i+1 bounds the left side by E[e^{-r(tau_{i+1}-tau_i)}U_{k-i-1}(tau_{i+1},S_{tau_{i+1}})|F_{tau_i}]. Here tau_{i+1} is F_{tau_i}-measurable and (B_{tau_i+u}-B_{tau_i})_{u>=0} is independent of F_{tau_i} (Brownian motion being continued after T, if necessary). So this conditional expectation is Pi_{k-i}(tau_i,q,S_{tau_i}) with q=(tau_{i+1}-tau_i)/(T-tau_i) (any q if tau_i=T), which is at most U_{k-i}(tau_i,S_{tau_i}).

Since tau_1 is deterministic and theta>=tau_1, for k>=2 the value of any schedule and exercise time is at most

(2.2) max_{0<=u<=T} E[e^{-ru}U_{k-1}(u,S_u)],

the maximum being attained because the expectation is continuous in u. For k=1 the only value is E[e^{-rT}g(S_T)].

*Attainment.* Let k>=2, let tau_1 be a maximiser in (2.2), and tau_{i+1}=tau_i+q_{k-i}(tau_i,S_{tau_i})(T-tau_i) for 1<=i<k. As q_1=1, tau_k=T. Exercise at the first i<k with g(S_{tau_i})=U_{k-i}(tau_i,S_{tau_i}), and at T if there is none. This is a Markov policy, and all inequalities above are equalities for it. So the supremum is attained and equals (2.2). For k=1 there is nothing to prove. This proves (b). ∎

## 3. Facts for r > 0

From here on r>0, V is the American value function, Y_t=sigma^{-1}log(S_t/b(t)), and G(t,s)=V(t,s)-g(s).

**(F1)** V is continuous on [0,T]x(0,infinity), V >= g, V(T,.)=g; V is convex and nonincreasing in s with slope >= -1, and nonincreasing in t. b is continuous and nondecreasing on [0,T], where b(T)=K, and 0<b<K on [0,T). For t<T: V(t,s)=K-s if s<=b(t), and V(t,s)>g(s) if s>b(t). On {t<T, s>b(t)}, V is C^{1,2} and V_t + rsV_s + (1/2)sigma^2 s^2 V_ss = rV. (Jacka 1991; Peskir-Shiryaev, *Optimal Stopping and Free-Boundary Problems*, sec. 25.)

**(F2)** b is C^infinity on [0,T). (Chen-Chadam, SIAM J. Math. Anal. 38 (2007); Bayraktar-Xing, SIAM J. Math. Anal. 41 (2009). As b depends only on T-t, t=0 is an interior point.) This is used only in Sections 6 and 8, on [0,3T/4].

**(F3)** (Early exercise premium.) e^{-rt}V(t,S_t) + rK int_0^t e^{-ru}1{S_u<b(u)}du is a bounded martingale on [0,T]. (Kim 1990; Jacka 1991; Carr-Jarrow-Myneni 1992.)

In particular A=V(0,S_0)=g(S_0) if and only if S_0<=b(0).

**Loss formula.** By (F3) and optional stopping, for stopping times nu <= theta <= T,

(3.1) V(nu,S_nu) - E[e^{-r(theta-nu)}g(S_theta) | F_nu] = E[ rK int_nu^theta e^{-r(u-nu)}1{Y_u<0}du + e^{-r(theta-nu)}G(theta,S_theta) | F_nu ].

(Put Y_T=sigma^{-1}log(S_T/K); a single time does not matter in the integral.) Both terms on the right are >= 0. The left side is the *loss-to-go* from nu when exercise takes place at theta. For nu=0 it is the loss of theta.

**Lemma 1.** (i) If t<T and s=b(t)e^{sigma y} with y>0, then G(t,s) <= min(K, K(e^{sigma y}-1)) <= C y^{1/2}.
(ii) Let T_2=3T/4. There is c_1>0 with G(t,s) >= c_1 min(y^2,1) whenever t<=T_2, b(t)<s<K, s=b(t)e^{sigma y}.

*Proof.* (i) V(t,s)<=V(t,b(t))=K-b(t). For s<K this gives G<=s-b(t). For s>=K, G=V<=K-b(t)<=s-b(t). Also G<=K, and b(t)<=K.
(ii) Put beta=b(T_2)<K, s_0=(b(t)+K)/2 and H(s)=V(t,s)-(K-s). For b(t)<s<=s_0 the equation in (F1), with V_s<=0 and V_t<=0, gives (1/2)sigma^2s^2V_ss >= rV >= r(K-s) >= r(K-beta)/2. So V_ss >= c:=r(K-beta)/(sigma^2K^2). As H(b(t))=0 and H'=1+V_s>=0, integrating twice gives H(s)>=(c/2)(s-b(t))^2 for b(t)<=s<=s_0. For s_0<=s<K, H(s)>=H(s_0)>=(c/2)((K-beta)/2)^2, since H is nondecreasing. Finally s-b(t)>=b(0) sigma y. ∎

**Lemma 2 (the next date is known).** Let (tau_i) be a k-date adaptive schedule, nu a stopping time, and d(nu) the first date strictly after nu (infinity if there is none). Then d(nu) is F_nu-measurable, and it is a stopping time. If nu<T, then d(nu)<=T.

*Proof.* Put tau_0=0, F_{tau_0}=F_0 and tau_{k+1}=infinity. Then tau_{i+1} is F_{tau_i}-measurable for 0<=i<=k (tau_1 is deterministic). On {tau_i<=nu<tau_{i+1}}, an event of F_nu, d(nu)=tau_{i+1}; with ties the event selects the last of the tied dates. For an F_{tau_i}-measurable R, the variable R1{tau_i<=nu} is F_nu-measurable. So d(nu) is F_nu-measurable (on {nu=infinity} it is infinity). As d(nu)>nu on {nu<infinity}, {d(nu)<=t}={d(nu)<=t}∩{nu<=t}∈F_t. The last claim holds because tau_k=T. ∎

## 4. The classification (a)

By Section 1 it remains to consider r>0.

*k=1.* The only schedule is {T}, so D_1=P_1=A-E[e^{-rT}g(S_T)]. Since G(T,.)=0, (3.1) with nu=0, theta=T gives D_1=rK E int_0^T e^{-ru}1{S_u<b(u)}du. This is positive because P(S_u<b(u))>0 for every u in (0,T). (This holds whether or not A=g(S_0).) With Section 1: D_1=P_1=0 iff r<=0.

*k>=2 and A=g(S_0).* The preset schedule {0,T} with exercise at 0 has value g(S_0)=A. So D_k=P_k=0.

*k>=2 and A>g(S_0).* Then S_0>b(0). By Section 2 some schedule (tau_i) and exercise time theta have loss exactly D_k. Since tau_1 is deterministic, F_0 is trivial and tau_k=T>0, there is (off a null set) a deterministic index i such that tau_1=...=tau_{i-1}=0<tau_i, and d:=tau_i is deterministic. The event {theta=0} is in F_0 and has probability 0 or 1. If it has probability 1, the loss is G(0,S_0)>0. Otherwise theta>=d a.s., and by (3.1) the loss is at least rKe^{-rT}int_0^d P(S_u<b(u))du>0. So 0<D_k<=P_k. ∎

## 5. The rule of (e): D_k <= K exp(-(1-eps) sqrt(k/8)) for large k

Fix eta∈(0,1/4) and zeta∈(0,1/8]. Put c=max(1,|r/sigma-sigma/2|), y_0=eta/(16c), beta=2c/y_0, and

 Psi(t,y)=y^{1/2}e^{-beta t}.

Use the step of (e). By continuity and monotonicity of b on [0,T], the largest h exists; it is positive for y>0. For fixed (t,y) the admissible h form a closed interval [0,h(t,y)], and {(t,y):h(t,y)>=a} is relatively closed in [0,T)x(0,infinity), so h is a Borel function. For n>=0 let l_n(t,y) be the loss-to-go of the rule of (e) from time t<T with Y_t=y>0 when n of the dates tau_1,...,tau_{k-1} remain to be fixed (T is available in addition). For n=0, t is the date tau_{k-1} and the holder exercises there, so l_0=G. At a date with Y<=0 the holder exercises and G=0, so the loss-to-go is 0. It is also 0 at time T, where V=g.

**Proposition 3.** There are x_0∈(0,1) and a constant Gamma, depending only on eta, zeta and the contract (not on S_0), such that the following holds. If n>=1, l_{n-1}<=C_{n-1}Psi on [0,T)x(0,infinity) and the rule uses x_n=x∈(0,x_0], then l_n<=C_nPsi with

(5.1) C_n = C_{n-1}(1-(1-eta)x/8) + Gamma exp(-(1-2zeta)^2/(2x)).

Moreover x_0 may be replaced by any smaller positive number, with the same Gamma.

*Proof.* Start at (t,y) and let h be the gap chosen by the rule. Put D=sigma^{-1}log(b(t+h)/b(t))∈[0,zeta y]. By continuity of b, h>0. As b is nondecreasing, for 0<=s<=h

(5.2) Y_{t+s} >= y - cs - D + W_s, and Y_{t+h} = y + (r/sigma-sigma/2)h - D + W_h,

where W_s=B_{t+s}-B_t. Since h<=min(T,xy^2)<=(Tx)^{1/2}y, we have ch<=zeta y as soon as c(Tx_0)^{1/2}<=zeta, which we require of x_0.

*Running cost.* By (5.2), Y can be negative in (t,t+h] only if min_{s<=h}W_s<=-(1-2zeta)y. This has probability 2Phi(-(1-2zeta)y/sqrt h)<=exp(-(1-2zeta)^2/(2x)), as h<=xy^2. So the running cost in (3.1) on (t,t+h] is at most rKh exp(-(1-2zeta)^2/(2x)). Moreover h<=min(T,xy^2)<=T^{3/4}(xy^2)^{1/4}<=T^{3/4}y^{1/2}<=T^{3/4}e^{beta T}Psi(t,y). This gives the last term of (5.1), with Gamma=rKT^{3/4}e^{beta T}.

*Cost after t+h.* If t+h=T it is 0. Otherwise it is at most C_{n-1}E[Psi(t+h,Y_{t+h});Y_{t+h}>0]. It remains to show, with q^+=max(q,0),

(5.3) e^{-beta h}E[(Y_{t+h}^+)^{1/2}] <= y^{1/2}(1-(1-eta)x/8).

Put delta=ch/y<=zeta<1. As t+h<T, either D=zeta y or h=xy^2, by the maximality of h.

*Case D=zeta y.* By (5.2), Y_{t+h}^+<=(y(1-zeta)+ch)+W_h^+, so by Jensen E[(Y_{t+h}^+)^{1/2}]<=y^{1/2}(1-zeta+c(Tx)^{1/2}+x^{1/2})^{1/2}<=y^{1/2}(1-zeta/2)^{1/2}<=y^{1/2}(1-zeta/4) if x_0 is small. If also x_0<=2zeta, this is <=y^{1/2}(1-x/8).

*Case h=xy^2.* Dropping D>=0, Y_{t+h}<=y(1+v) with v=delta+x^{1/2}xi and xi standard normal. Let p(v)=1+v/2-v^2/8+v^3/16. Then

 p(v)^2-(1+v) = (v^4/256)(20-4v+v^2) >= 0,

and p>0 on [-1,infinity), because p(-1)=5/16 and p'(v)=1/2-v/4+3v^2/16>0. Hence (1+v)^{1/2}<=p(v) for v>=-1, and

 E[((1+v)^+)^{1/2}] <= E p(v) + E[|p(v)|;v<-1].

Here E p(v)=1+delta/2-(x+delta^2)/8+(3x delta+delta^3)/16<=1-x/8+delta, using x,delta<=1. The event v<-1 forces x^{1/2}xi<-1, so the last term is <=Ce^{-1/(4x)}<=eta x/16 if x_0 is small. Altogether

 E[((1+v)^+)^{1/2}] <= 1-(1-eta/2)x/8+ch/y.

If y<=y_0, then ch/y=cxy<=eta x/16, and (5.3) follows. If y>y_0, then ch/y<=ch/y_0, and since 1-(1-eta/2)x/8>=1/2 the right side is at most (1-(1-eta/2)x/8)(1+2ch/y_0)<=(1-(1-eta/2)x/8)e^{beta h}. Again (5.3) follows. ∎

By Lemma 1(i), l_0<=C_0Psi for some constant C_0.

**Choice of x_n.** First use x_n=x_0 for n<=n_0. The recursion (5.1) with constant x_0 is a contraction with fixed point 8Gamma exp(-(1-2zeta)^2/(2x_0))/((1-eta)x_0). So for n_0 large, C_{n_0} is at most twice this number. Let L_n=log(1/C_n). Then L_{n_0}>=(1-2zeta)^2/(2x_0)-log(1/x_0)-C', with C' independent of x_0. By taking x_0 small at the start we make L_{n_0} larger than any number prescribed in terms of eta, zeta and Gamma, and ensure (1+eta)L_{n_0}>(1-2zeta)^2/(2x_0). For n>n_0 let

 x_n=(1-2zeta)^2/(2(1+eta)L_{n-1}).

As long as L is nondecreasing, x_n<=x_0. The last term of (5.1) is Gamma C_{n-1}^{1+eta}, and Gamma C_{n-1}^{eta}=Gamma e^{-eta L_{n-1}}<=eta x_n/8 if L_{n_0} is large. So C_n<=C_{n-1}(1-(1-2eta)x_n/8), hence

 L_n>=L_{n-1}+(1-2eta)x_n/8, and L_n^2>=L_{n-1}^2+(1-2eta)x_nL_{n-1}/4 = L_{n-1}^2+(1-2eta)(1-2zeta)^2/(8(1+eta)).

In particular L is nondecreasing, which closes the induction, and

 liminf_n L_n/sqrt n >= ( (1-2eta)(1-2zeta)^2/(8(1+eta)) )^{1/2}.

Let k>=2 and start at time 0 with Y_0>0 and n=k-1 dates to be fixed. The numbers x_n, C_n and L_n depend on eta, zeta and the contract, but not on S_0 or k. The loss of the rule is at most C_{k-1}Psi(0,Y_0). Hence, for all S_0>b(0) and k>=2,

(5.4) D_k(S_0) <= loss of the rule <= C_{k-1} sqrt(Y_0) = sqrt(Y_0) e^{-L_{k-1}}.

The rule is a Markov policy: tau_1 is deterministic, and each later date, like the decision to exercise, is a Borel function of the current date, the current price and the number of dates left (after a date with Y<=0 the next date is T, by definition). On a compact J in (b(0),infinity), sqrt(Y_0) is bounded. Given eps, choose eta and zeta so that the constant in the last liminf exceeds (1-eps)/sqrt 8. This proves (e). Letting eta, zeta->0 also gives

(5.5) liminf_k inf_{S_0∈J} k^{-1/2}log(K/D_k(S_0)) >= 1/sqrt 8. ∎

## 6. No adaptive schedule does better: proof of (d)

Fix a nonempty compact J in (b(0),infinity), eta∈(0,1/4), m>=1 and omega∈(0,1), and put lambda=1/8+pi^2/(8m^2). We prove:

**Proposition 4.** There is Lambda_0, depending only on J, eta, m, omega and the contract, such that, if S_0∈J, k>=1, Lambda>=Lambda_0, and some k-date adaptive schedule with some exercise time theta has loss at most Ke^{-Lambda}, then

(6.0) k >= e^{-2omega}(1-eta)Lambda^2/lambda.

Since e^{-2omega}(1-eta)/lambda->8 as omega, eta->0 and m->infinity, this gives (d). (The set J in (d) is nonempty, as in (c). For an empty J there would be no S_0 to consider, and the assertion of (d) would hold trivially.)

In the proof, constants and o(1) terms (as Lambda->infinity) may depend on J, eta, m, omega and the contract, but not on S_0∈J, on k, or on the schedule. Statements are asserted for all Lambda beyond a bound of the same kind ("large Lambda"). Fix a schedule and theta as in the proposition. Recall theta<=T.

### 6.1 The scenario, localized to E

On [0,T_2], T_2=3T/4, (F2) gives dY=dB+mu(t)dt with mu=(r-sigma^2/2)/sigma-b'/(sigma b)∈C^1[0,T_2]. Let M=max_{[0,T_2]}|mu|. Put

 psi(z)=e^{z/2}cos(pi z/(2m)), u*=(1-eta)Lambda/lambda, a=(1/2)T^{1/2}e^{-m}(u*)^{-1/2}.

So a->0 and a^{-2}=O(Lambda). For large Lambda, a<Y_0 for all S_0∈J, ae^m<=1 and b(t)e^{sigma ae^m}<K for all t<=T_2.

*The event E.* Let H=inf{t∈[0,T_2]:Y_t<=a}; it is positive, and may exceed T/4 or be infinite. Put

 H_0=H∧(T/4), E={H<=T/4}.

Then E∈F_{H_0}, and H=H_0, Y_{H_0}=a on E. Also P(E)>=p:=P(Y hits 0 by time T/4)>0 (Girsanov), and p can be chosen the same for all S_0∈J, because Y_t is increasing in S_0, so that this probability is smallest at S_0=max J; this maximum exists and lies in (b(0),infinity), because J is a nonempty compact subset of that interval. **Everything below takes place on E; off E nothing is charged.**

*Clock and cutoff.* On E put, for t>=H and as long as Y>0 on [H,t],

 Z_t=log(Y_t/a), U(t)=int_H^t du/Y_u^2 (the "clock"),

and let sigma* be the first t>=H at which U(t)=u* or |Z_t|=m. Before sigma*, Y<=ae^m, so sigma*-H<=a^2e^{2m}u*=T/4. Off E put sigma*=H_0=T/4, a dummy endpoint. In all cases H_0<=sigma*<=T/2, and H_0, sigma* are stopping times. On E, for H<=t<=sigma*, ae^{-m}<=Y_t<=ae^m<=1 and U(t)<=u*. Z and U are never used after sigma*.

*Removing the drift on E after H.* Let P~ on F_{T_2} have density

 dP~/dP = exp( -int_0^{T_2} chi_s mu(s)dB_s - (1/2)int_0^{T_2} chi_s mu(s)^2ds ), chi_s=1{H<s, H<=T/4}.

The integrand is bounded and predictable, so this is a probability density. It equals 1 off E, and its conditional expectation given F_{H_0} is 1, so P~=P on F_{H_0}. Under P~, B_t+int_0^t chi_s mu(s)ds is a Brownian motion, so on E the process Y is a driftless Brownian motion on [H,T_2] started from a.

For a stopping time N with H_0<=N<=sigma*, dP/dP~ on F_N equals 1 off E and, on E,

 exp( int_H^N mu dY - (1/2)int_H^N mu^2dt ), int_H^N mu dY = mu(N)Y_N-mu(H)Y_H-int_H^N Y mu'dt.

As 0<Y<=1 on [H,sigma*] and mu, mu' are bounded on [0,T_2], this density is >=c_2>0 everywhere.

*Conditioning on no exit.* Under P~, on E, Ito's formula gives dZ=dY/Y-dt/(2Y^2). So Z, run in the clock U up to sigma*, is a Brownian motion with drift -1/2 started at 0, stopped at the first exit from (-m,m) or at clock u*, independently of F_{H_0}. One checks (1/2)psi''-(1/2)psi'=-lambda psi, psi(0)=1, psi(±m)=0 and 0<psi<=e^{m/2} on (-m,m). So, on E, e^{lambda U(t)}psi(Z_t), H<=t<=sigma*, is a bounded P~-martingale starting from 1. Let Q on F_{T_2} have density

 dQ/dP~ = e^{lambda U(sigma*)}psi(Z_{sigma*}) on E, 1 off E.

This is a probability measure, Q=P~=P on F_{H_0}, and since psi(±m)=0 we have Q-a.s. on E: |Z|<m on [H,sigma*] and U(sigma*)=u*.

*The transfer inequality.* For **every** stopping time nu (with values in [0,infinity]) and every F_nu-measurable R>=0,

(6.1) E[R; E∩{H<=nu<=sigma*}] >= c_3 E_Q[R e^{-lambda U(nu)}; E∩{H<=nu<=sigma*}].

*Proof.* Let N=(nu∨H_0)∧sigma*, a stopping time in [H_0,sigma*]. On E, H<=nu<=sigma* holds if and only if nu=N. The variable R'=R1{nu=N}1_E is F_N-measurable, because F_nu and F_N agree on {nu=N} and E∈F_{H_0}⊂F_N. So E[R']=E~[R' dP/dP~|_{F_N}]>=c_2E~[R']. The density of Q with respect to P~ on F_N is e^{lambda U(N)}psi(Z_N)<=e^{m/2}e^{lambda U(N)} on E. Hence E_Q[R'e^{-lambda U(N)}]<=e^{m/2}E~[R'], and (6.1) holds with c_3=c_2e^{-m/2}. ∎

*Boundary cases.* If nu=0, then, as H>0, the event E∩{H<=nu<=sigma*} is empty and both sides are 0; U(0) is not evaluated. The same holds wherever nu<H, in particular for nu=theta on {theta<H}, and wherever nu>sigma*, in particular nu=infinity. If H>T/4 or H=infinity, we are off E and both sides receive nothing. On the event that is kept, U(nu) is defined and lies in [0,u*].

### 6.2 Exercise before the end of the scenario is unlikely

*Before H.* On {theta<H_0} we have theta<T/4 and Y_theta>a. We split this event according to S_theta, which is observed at theta. The event J_1={theta<H_0, S_theta<K} is in F_theta, and on it G(theta,S_theta)>=c_1a^2 by Lemma 1. The event J_2={theta<H_0, S_theta>=K} is also in F_theta. The future event E is not part of J_2; it stays inside a conditional probability. On J_2, using the American value and the strategy "exercise at H if H<=T/4",

 G(theta,S_theta)=V(theta,S_theta)>=E[e^{-r(H-theta)}(K-S_H)^+1_E | F_theta]>=cP(E|F_theta),

because on E, S_H=b(H)e^{sigma a}<=b(T/4)e^{sigma a}, which is bounded away from K. Integrating over J_2 gives E[G(theta,S_theta);J_2]>=cP(J_2∩E). By (3.1), Ke^{-Lambda}>=ca^2P(J_1) and Ke^{-Lambda}>=cP(J_2∩E). On E, theta<H is the same as theta<H_0. Therefore P(E∩{theta<H})<=C Lambda e^{-Lambda}=o(1). Let

 𝒜=E∩{theta>=H}=E∩{theta>=H_0}∈F_{H_0}. Then Q(𝒜)=P(𝒜)>=p-o(1).

*During the scenario.* On E∩{H<=theta<=sigma*}, S_theta<K and Y_theta>=ae^{-m}, so G(theta,S_theta)>=c_1a^2e^{-2m}. By (3.1) and (6.1) with nu=theta, R=1, and U<=u*,

 Ke^{-Lambda}>=ca^2P(E∩{H<=theta<=sigma*})>=ca^2e^{-lambda u*}Q(E∩{H<=theta<=sigma*}).

As lambda u*=(1-eta)Lambda, Q(𝒜∩{theta<=sigma*})<=C Lambda e^{-eta Lambda}=o(1).

### 6.3 Long gaps are unlikely

On E, call H and every date in (H,sigma*) a *checkpoint*. List them in increasing order: nu_0=H on E and nu_0=infinity off E; given nu_j, let nu_{j+1}=d(nu_j) if this is <sigma*, and infinity otherwise. By Lemma 2 these are stopping times (note {d(nu_j)<sigma*}∈F_{d(nu_j)}). As tau_k=T>sigma*, at most k-1 dates lie in (H,sigma*), so at most k of the nu_j are finite. For a checkpoint nu_j let rho_j=d(nu_j)-nu_j; since nu_j<T, d(nu_j)<=T, and rho_j is F_{nu_j}-measurable by Lemma 2. Let

 X(u)=(1+eta)/(2(Lambda-lambda u)), 0<=u<=u*.

X is increasing, and X<=(1+eta)/(2eta Lambda), because Lambda-lambda u>=eta Lambda.

*The first bad checkpoint.* A finite nu_j is bad if theta>nu_j and rho_j>X(U(nu_j))Y_{nu_j}^2. This is an event of F_{nu_j}. Let nu be the first bad checkpoint, and nu=infinity off E or if no checkpoint is bad. Then nu is a stopping time, and {nu<infinity}⊂E∩{H<=nu<sigma*}. Only on {nu<infinity} define

 h'=X(U(nu))Y_nu^2 <= (1+eta)/(2eta Lambda).

As nu<=T/2, for large Lambda we have nu+h'<=T_2 on {nu<infinity}. Exercise takes place at dates only, theta>nu, and the next date after nu is later than nu+h'. So theta>=nu+h', and by (3.1)

(6.2) Ke^{-Lambda}>=rKe^{-rT}E[ int_nu^{nu+h'}1{Y_t<0}dt; nu<infinity ].

*The conditional occupation, under the original law P.* On {nu<infinity} and for (1-eta/4)h'<=s<=h', since |mu|<=M on [0,T_2],

 P(Y_{nu+s}<0|F_nu)>=Phi(-z), z=(Y_nu+Ms)/sqrt s, z^2<=(1+MXY_nu)^2/((1-eta/4)X), X=X(U(nu)).

Here XY_nu->0 uniformly and (1+MXY_nu)^2/X<=1/X+3MY_nu for large Lambda. So z^2/2<=(Lambda-lambda U)/((1+eta)(1-eta/4))+C<=(Lambda-lambda U)/(1+eta/2)+C, with U=U(nu), as (1+eta)(1-eta/4)>=1+eta/2 for 0<eta<1. Since Phi(-z)>=ce^{-z^2/2}/(1+z), z=O(Lambda^{1/2}) and h'>=Y_nu^2/(2Lambda),

 P-a.s. on {nu<infinity}: E[ int_nu^{nu+h'}1{Y_t<0}dt | F_nu ] >= R, R:=c Lambda^{-3/2}Y_nu^2 exp(-(Lambda-lambda U(nu))/(1+eta/2))1{nu<infinity}.

*Transfer at nu only.* R is F_nu-measurable, that is, known at the checkpoint. We apply (6.1) to R at the time nu. The measures P~ and Q are not used on (nu,nu+h'], where Y may become negative and their densities relative to P are not controlled. With Y_nu>=ae^{-m}, (6.2) and (6.1) give

 Ke^{-Lambda}>=cE[R;nu<infinity]>=c a^2Lambda^{-3/2}E_Q[ exp(-lambda U(nu)-(Lambda-lambda U(nu))/(1+eta/2)); nu<infinity ].

The exponent equals -Lambda+(Lambda-lambda U(nu))(eta/2)/(1+eta/2)>=-Lambda+eta^2Lambda/(2+eta). Hence Q(nu<infinity)<=C Lambda^{5/2}e^{-eta^2Lambda/(2+eta)}=o(1).

### 6.4 Modulus of continuity under Q

Let d=e^2(1+eta)/(2eta Lambda). On E regard Z as a function of the clock on [0,U(sigma*)]; Q-a.s. this interval is [0,u*]. We claim

(6.3) Q( E; |Z(u+s)-Z(u)|>omega for some 0<=s<=d, u>=0, u+s<=u* ) = o(1).

Work conditionally on F_{H_0}, on E, and let R^o(u), u>=0, be a Brownian motion with drift -1/2 from 0; under P~, Z in its clock has the law of R^o stopped on leaving (-m,m) or at clock u*. By Girsanov and the classical bound P(|B|<m on [0,u])<=(4/pi)e^{-pi^2u/(8m^2)}, the probability that R^o does not leave (-m,m) by clock u is at most e^{m/2}e^{-u/8}(4/pi)e^{-pi^2u/(8m^2)}=Ce^{-lambda u}. Let O_j be the event that Z has oscillation (supremum minus infimum) more than omega/2 on the clock window [jd,(j+1)d]∩[0,u*], jd<u*. The density of Q at clock ((j+1)d)∧u* is at most e^{m/2}e^{lambda(j+1)d}, and it vanishes unless Z has not left (-m,m) by then. So by the Markov property at clock jd,

 Q(O_j|F_{H_0})<=e^{m/2}e^{lambda(j+1)d}·Ce^{-lambda jd}·pi_d<=C'pi_d on E,

where pi_d is the probability that R^o has oscillation more than omega/2 in clock time d. We have pi_d<=Ce^{-c omega^2/d} for small d, which is exponentially small in Lambda. There are O(Lambda^2) windows, and two clock values at distance <=d lie in one window or two adjacent ones. This proves (6.3).

### 6.5 Counting dates

By 6.2-6.4 and Q(𝒜)>=p/2, for large Lambda there is a path in 𝒜 with the following properties: |Z|<m on [H,sigma*] and U(sigma*)=u*; theta>sigma*; no checkpoint is bad; and Z oscillates by at most omega over clock lengths <=d. On this path theta>nu_j for every checkpoint, so rho_j<=X(U(nu_j))Y_{nu_j}^2 for every checkpoint. 

Consider the interval from a checkpoint nu_j to the next date, and let u_j=U(nu_j). As long as the clock elapsed since nu_j is at most min(d,u*-u_j), Y>=Y_{nu_j}e^{-omega}, so the elapsed clock is at most e^{2omega}rho_j/Y_{nu_j}^2<=e^{2omega}X(u_j)<d. By continuity, the interval covers a clock length of at most e^{2omega}X(u_j) within [u_j,u*]. These intervals cover [0,u*], and X is increasing, so each contributes at most e^{2omega} to int_0^{u*}du/X(u). The last interval reaches sigma* because T>sigma* is a date. There are at most k checkpoints. Therefore

 k >= e^{-2omega}int_0^{u*}du/X(u) = (2e^{-2omega}/(1+eta))(Lambda u*-lambda (u*)^2/2) = e^{-2omega}(1-eta)Lambda^2/lambda.

This is (6.0), and Proposition 4 and (d) are proved. ∎

## 7. Proof of (c) and (f)

*(c).* Let J be a nonempty compact subset of (b(0),infinity) and Lambda_k(S_0)=log(K/D_k(S_0)), which is finite by Section 4 and >=0 because D_k<=A<=K. By (5.5), liminf_k inf_J k^{-1/2}Lambda_k>=1/sqrt 8. In particular inf_J Lambda_k->infinity. By Section 2 the loss D_k(S_0)=Ke^{-Lambda_k(S_0)} is attained by a schedule with an exercise time. So for every delta∈(0,1), (d) applies with Lambda=Lambda_k(S_0) for all S_0∈J as soon as k is large, and gives Lambda_k(S_0)^2<=k/(8-delta). Hence limsup_k sup_J k^{-1/2}Lambda_k<=(8-delta)^{-1/2} for every delta. As J is nonempty, sup_J |k^{-1/2}Lambda_k-1/sqrt 8| is the larger of the two numbers sup_J k^{-1/2}Lambda_k-1/sqrt 8 and 1/sqrt 8-inf_J k^{-1/2}Lambda_k, and it is >=0. By the two bounds, neither number has a positive limsup as k->infinity. This gives the uniform limit.

*Failure of uniformity on the whole region.* Fix k>=2. The schedule {0,T} with exercise at 0 gives D_k(S_0)<=V(0,S_0)-g(S_0)->0 as S_0 decreases to b(0), by continuity of V. Also D_k(S_0)<=V(0,S_0)<=K P(min_{t<=T}S_t<K)->0 as S_0->infinity. So for each k>=2, k^{-1/2}log(K/D_k) is unbounded on (b(0),infinity).

*(f).* Let J be a nonempty compact subset of (b(0),infinity); for an empty set of starting prices the uniformity asserted in (f) is trivial. D_k is nonincreasing in k and tends to 0 by (c), so N(eps) is finite. For fixed k, D_k(S_0) is positive (Section 4) and continuous in S_0: it is V(0,S_0) minus (2.2) (or minus the European value if k=1), and (2.2) is a maximum over the compact set u∈[0,T] of a jointly continuous function of (u,S_0). So inf_J D_k>0 for each k, and N(eps)->infinity uniformly on J as eps->0. With n=N(eps)>=2, D_n<=eps K<D_{n-1}, that is, Lambda_{n-1}<log(1/eps)<=Lambda_n. By (c), log(1/eps)=(1+o(1))sqrt(n/8), uniformly on J. Hence N(eps)=(8+o(1))log^2(1/eps), uniformly on J. ∎

## 8. Dates fixed in advance: proof of (g)

Let r>0 and S_0>b(0). This section proves the order bound only; constants may depend on S_0.

**Upper bound.** Let D={T/k,2T/k,...,T}, a preset schedule with k dates including T. Put tau*=inf{t<T:S_t<=b(t)}, and exercise at the first date >=tau*. If tau*=infinity, then S_t>b(t) for all t<T, so S_T>=K, and exercise at T gives 0, as the optimal rule does; nothing is lost. Otherwise let d>=tau* be that date. Given F_{tau*}, the value received, discounted to tau*, is at least e^{-r(d-tau*)}K-S_{tau*} in conditional mean, against V=K-S_{tau*}. The loss is at most K(1-e^{-r(d-tau*)})<=rKT/k.

**Lower bound.** Let q=P(tau*<=T/2)>0. By Girsanov on [0,T/2], the law of tau* on (0,T/2] is absolutely continuous. Let M=max|mu| over [0,3T/4], with mu the drift of Y as in Section 6.1. Let D be a set of at most k dates containing T, and h=gamma/k. Let N be the event that tau*<=T/2 and tau* lies within h of a date. The union of these neighbourhoods has length <=2gamma, so P(N)<=q/4 for some fixed gamma>0 and all k and D. Let theta be any stopping time with values in D, and put eps=q/8. Take k>=k_0, where k_0 is so large that h<=min(1,T/4), M sqrt h<=q/8 and Phi(-M sqrt h)>=1/3. On {tau*<=T/2} one of the following holds.

* E_1: theta<tau* and (S_theta>=K or Y_theta>=eps sqrt h).
* E_2: theta<tau*, S_theta<K and 0<Y_theta<eps sqrt h.
* E_3: theta>=tau*.

These events include the condition tau*<=T/2, which need not be known at an early exercise time theta. It is known if theta is at least T/2. So we condition on their observable parts.

*E_2.* Let R_2={theta<tau*, theta<=T/2, S_theta<K, 0<Y_theta<eps sqrt h}∈F_theta. Then E_2⊂R_2. Let J be the event that Y does not reach 0 within time h after theta. On R_2, P(J|F_theta)<=P(min_{s<=h}W_s>-eps sqrt h-Mh)<=eps+M sqrt h<=q/4. On E_2 minus J, tau*<=T/2 lies within h of the date theta, so N occurs. Hence E_2∪(E_3∩N)⊂(R_2∩J)∪N has probability at most q/2, and P(E_1)+P(E_3 minus N)>=q/2.

*E_1.* Let R_1={theta<tau*, theta<=T/2, S_theta<K, Y_theta>=eps sqrt h} and R_1'={theta<tau*, theta<=T/2, S_theta>=K}, both in F_theta. On R_1, G(theta,S_theta)>=c_1eps^2h by Lemma 1. On R_1',

 G(theta,S_theta)=V(theta,S_theta)>=E[e^{-r(tau*-theta)}(K-S_{tau*})1{tau*<=T/2}|F_theta]>=cP(tau*<=T/2|F_theta),

since S_{tau*}=b(tau*)<=b(T/2)<K there. Integrating over R_1', where the condition tau*<=T/2 is inside the conditional probability, gives E[G(theta,S_theta);R_1']>=cP(R_1'∩{tau*<=T/2}). As E_1⊂R_1∪(R_1'∩{tau*<=T/2}), the second term of (3.1) is at least chP(E_1).

*E_3 minus N.* This event is in F_{tau*}: {theta>=tau*}, {tau*<=T/2} and N are. There is no date in [tau*,tau*+h], so theta>tau*+h. Given F_{tau*}, the expected time that Y is negative in (tau*,tau*+h) is at least int_0^h Phi(-M sqrt s)ds>=h/3. So the first term of (3.1) is at least chP(E_3 minus N).

By (3.1) the loss is >=c'h=c'gamma/k for k>=k_0, uniformly in D and theta. So P_k>=c'gamma/k for k>=k_0. For k<k_0, P_k>=P_{k_0}>=c'gamma/k_0, because P_k is nonincreasing in k. This proves the bounds in (g). With them, c/(eps K)<=min{k:P_k<=eps K}<=ceil(rT/eps), which is the statement on the number of dates. ∎

## Where the constant comes from (heuristic, not part of the proof)

*From above.* At distance y from the boundary, a gap h=xy^2 passes the boundary with probability about e^{-1/(2x)}. If Y had no drift, the gap would multiply the mean of Y^{1/2} by about 1-x/8, so per unit of the clock int dt/Y^2 this mean would decrease at rate 1/8. The drift mu(t) of Y adds mu(t)Y/2 to the coefficient -1/8. This term tends to 0 as Y->0 at times bounded away from T, but far from the boundary it can outweigh 1/8. Section 5 controls the drift by the factor e^{-beta t} and the slack eta.

*From below.* Without drift, log Y in that clock is a Brownian motion with drift -1/2. Its survival in (-m,m) decays at rate lambda=1/8+pi^2/(8m^2), which decreases to 1/8 as m->infinity.

*They match* because both rates belong to L=(1/2)d^2/dz^2-(1/2)d/dz: Le^{z/2}=-(1/8)e^{z/2}, and psi=e^{z/2}cos(pi z/(2m)) is the version killed on the strip.

*Date count.* If the loss still to be controlled is e^{-L}, the crossing probability e^{-1/(2x)} must be about e^{-L}, so x is about 1/(2L). Each date raises L by x/8=1/(16L), so it raises L^2 by 1/8. After k dates L is about sqrt(k/8).

## Relation to known work

* *No early exercise.* The case r<=0, and the fact that the American put exceeds the European one exactly when r>0, are published (Healy, arXiv:2109.15157, Proposition 2; Albanese-Campolieti, *Advanced Derivatives Pricing and Risk Management*, Chapter 1, p. 96). They give the branch r<=0 and the case k=1 of (a).
* *Dates fixed in advance.* Howison (*A matched asymptotic expansions approach to continuity corrections for discretely sampled options. Part 2: Bermudan options*, sec. 3.4) treats equidistant exercise, Dupuis and Wang (arXiv:math/0505241) study an infinite horizon with mesh h, and Lai, Yao and AitSahlia (doi:10.1239/aap/1189518637) study boundary corrections. Part (g) gives the familiar upper order on an equidistant finite grid and a matching lower bound uniform over arbitrary deterministic placements.
* The exponential order in (c) appears only because the next date may depend on what has been observed at the current one.
