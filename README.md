# The hidden cost of precise timing in a binary signal

Plasma Lemon, project direction. ChatGPT generated the proof, exposition and tests.

**Research note for independent review, 30 December 2026.** A time-reversible recording can hide an irreversible mechanism. We combine the frequency of very short visits with the variance of complete visits to bound how much entropy any compatible finite Markov mechanism must produce. No limit on the number of hidden states is needed.

| Example | Earlier lower bound | Lower bound here | Known compatible upper bound |
| --- | ---: | ---: | ---: |
| Noisy sensor, equal unit rates and reliability parameter 1/2 | 0.10225826 | 0.14559159 | 0.14589585 |
| Alternating renewal signal, q = 1/20 | 1.89729710 | 2.47031297 | 2.736108 (approx.) |

Lower endpoints are rounded down. The first row removes more than 99.3% of the interval between the two bounds in the sensor paper at this parameter choice. This is a comparison of theoretical bounds. It does not estimate a device's actual dissipation. Priority is unconfirmed.

## Statement

Take a stationary irreducible finite continuous-time Markov chain with constant rates, even states under time reversal and two nonempty deterministic labels. Sample complete dwell times $T_i$ at entries to label $i$. Successive visits can be correlated. Write $\tau_i=E T_i$, $r=1/(\tau_1+\tau_2)$ and

$$
m_i=\frac{E T_i^2}{2\tau_i^2},\qquad y_i=\frac{1-m_i}{m_i}.
$$

Let $f_1(0+)$ denote the right limit of the entry-sampled density. Suppose $0<d<1$, $\tau_1 f_1(0+)\le 1-d^2$ and $0\le 3y_i\le d^2$ for each label. Then the stationary entropy production rate in units of Boltzmann's constant obeys

$$
\frac{\sigma}{r}\ \ge\ 4d\,\operatorname{atanh}d+
\sum_{i=1}^2\frac{4d^2 y_i}{d^2-y_i}.
$$

The first term charges transitions between labels. Each extra term charges transitions inside a label. A dwell with exponential variance contributes zero. The formula is a lower bound. It does not assert that a chain generating the entire signal can attain it.

## From the Markov chain to the finite equations

Let $F_{ab}=\pi_a Q_{ab}$ be stationary flux. Use $\sigma=\sum_{a<b}(F_{ab}-F_{ba})\log(F_{ab}/F_{ba})$, omitting absent pairs. A one-way pair gives infinite cost, so take bidirectional support. Divide all fluxes by $r$, the entry rate of either label. On each boundary pair write inward and outward flux as $w(1+t),w(1-t)$ for label 1. Thus $\sum w=1$, $\sum wt=0$ and label 2 uses $-t$. Internal oriented pairs have forward and reverse flux $v(1+j),v(1-j)$. A pair contributes $4v j\operatorname{atanh}j$ per cycle, with the analogous expression on the boundary.

On one label let $p_a=\pi_a/(r\tau)$ be conditional mass, $M=-\tau Q_{\rm block}$ with the full generator diagonal retained, and $k=M\mathbf1$. By first-step conditioning, remaining time in units of $\tau$ has mean $h$ and half second moment $g$ satisfying $Mh=\mathbf1$ and $Mg=h$. The exit rate in these units is $k$, so $\tau f(0+)=\sum w(1+t)k$ at the entry endpoints. This identification follows by conditioning on the entry state and considering a single immediate exit. Finite rates make the probability of multiple jumps in a small interval second order.

The Lean structure **Block** uses the following equations tested against every vertex function $b$. Boundary values refer to the endpoint in the label. Write $\Delta b=b_a-b_c$ on an internal edge oriented from $a$ to $c$.

* Stationarity gives $\sum vj\Delta b=\sum wt b$ by collecting incoming and outgoing fluxes.
* Exit flux gives $\sum p b k=\sum w(1-t)b$.
* Expanding $\sum p b Mz$ by pairs gives $\sum w(1-t)bz+\sum v[\Delta b+j(b_a+b_c)]\Delta z$. Use $z=h,g$ with the two right sides above.

This probabilistic interpretation is the informal part. The formal proof starts with these finite equations and positivity conditions.

## Proof outline

Testing with the constant function and using stationarity gives $\sum w(1+t)h=1$ and $m=\sum w(1+t)g=\sum ph$. Testing the first equation for remaining time with $h$ and applying stationarity to $h^2$ gives

$$
\sum v(\Delta h)^2+\sum wh^2=m.
$$

Testing exit flux with the reciprocal of $k$ (zero at zero) gives $\sum w(1-t)/k\le1$. By Cauchy-Schwarz, $H=\sum w\sqrt{1-t^2}$ satisfies $H^2\le\tau f(0+)$. Put $x=1-H^2$. Then $x\ge d^2$ and $\sum wt^2\le x$. The supporting-line inequality in **Timing.support** shows that the boundary cost is at least $4\sqrt{x}\operatorname{atanh}\sqrt{x}$.

For any real $a$, expand the two nonnegative sums

$$
\sum v(2j-a\Delta h)^2,\qquad
\sum w(ah-am-(am-2)t)^2.
$$

Using the identities above and $j\operatorname{atanh}j\ge j^2$ gives an internal cost of at least $a^2m(1-m)-(am-2)^2x$. Finiteness forces $x>y$. Maximizing the quadratic gives $4xy/(x-y)$. Finally, as $x$ increases from $d^2$, the boundary term gains at least $4(x-d^2)$ and each internal term loses at most $x-d^2$ under the stated restrictions. This proves the bound.

## Benchmark inputs and earlier work

[Dobrynin and Stroujkova](https://arxiv.org/abs/2611.24898) give the sensor model and the comparison endpoints. At $\gamma=f=1,\eta=1/2$, their stationary persistence $G$ has $G(0)=1$, $G'(0)=-\mu$, $\mu=11/24$ and $G''+3G'+(3\mu-3/16)G=0$. The residual-life relation $G'(t)=-\mu\Pr(T>t)$ gives $\tau f_T(0+)=108/121$. Integration yields $m=\mu(3-\mu)/(3\mu-3/16)=671/684$. Both labels have $y=13/671$. With $d=\sqrt{13}/11$ and $r=11/48$ the increase over the boundary term is exactly $13/300$. The upper comparison uses the paper's compatible model, with excess over the boundary term $\sqrt{13}\operatorname{atanh}(\sqrt{13}/25)/12$.

For [Aznagulov's renewal example](https://arxiv.org/abs/2609.14623), take the nonexponential label first. Its density has Laplace transform

$$
\widehat f(z)=\frac{2qz/(1+q)+c}{z^2+2(1+q)z+c},\qquad c=1+q+q^2.
$$

Differentiation at zero gives $\tau=2/(1+q)$ and $y=d^2/3$ for $d=(1-q)/(1+q)$. The leading large-$z$ coefficient gives $\tau f(0+)=1-d^2$. The other label is exponential. At $q=1/20$ we have $r=7/20$ and $d=19/21$. [Evidence Press, Corollary 4](https://evidencepress.org/releases/hidden-architecture-exact-signal/) already gives the boundary term. Adding the variance information raises it by $361/630$. This respects the sharpness of the earlier bound for its smaller set of observables.

Related work includes [Skinner and Dunkel](https://arxiv.org/abs/2105.08681) on waiting-time information and [Pietzonka and Coghi](https://arxiv.org/abs/2305.15392) on counting observables. We make no claim to have introduced variance-based bounds or the initial-density bound.

## Verification and reproduction

Open [Timing.lean](Timing.lean) in [Lean](https://live.lean-lang.org/) with stable Lean 4.37.1 and Mathlib, or run `lake env lean Timing.lean` in a matching Mathlib project. **Timing.network** proves the inequality from the finite equations. **Timing.sensor** and **Timing.renewal** prove the two exact increases given the stated input statistics. All six axiom reports listed only propext, Classical.choice and Quot.sound. The stochastic interpretation, extraction of benchmark inputs, literature comparisons, numerical enclosures and upper bounds are outside Lean.

Run `node checks.js` and `python attack.py` with NumPy. The last four pairs in original-results.json enclose the sensor lower comparison, improved lower bound, upper comparison and renewal lower bound in units of 10⁻²⁰. The Python suite tests 5,000 networks including perturbed rings and fast internal loops. See stress-results.json. Both programs also explore a stronger finite-size formula that is outside the theorem. Numerical tests cannot establish sharpness, and small negative differences on equality examples are consistent with floating-point roundoff.

No peer review or independent priority determination has been completed.
