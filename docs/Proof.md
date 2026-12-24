# Mathematical Proof Guide: Macroscopic Cycle Winding and Exponential Counterflow Cancellation in the Three-Dimensional Bose–Hubbard Mott Insulator

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Verification](Verification.md) ·
[Downstream check](../scripts/Downstream.lean) ·
[Finite arithmetic check](../scripts/finite_checks.py)

This document provides a self-contained mathematical roadmap of the formal
proof of all twenty-five public theorems in [`Solution.lean`](../Solution.lean)
(compared against [`Challenge.lean`](../Challenge.lean) via
[`comparator.json`](../comparator.json)). Every major step links directly to its
Lean 4.36.0 declaration in [`Winding/`](../Winding/),
[`Specification.lean`](../Specification.lean),
[`BaseSolution.lean`](../BaseSolution.lean), or [`Mott/`](../Mott/).

## Quick navigation

| Stage | Key modules and declarations |
| --- | --- |
| Unified shared-threshold theorem (`JointWinding`) | [`joint_winding`](../Winding/JointMain.lean#L15), [`joint_axis`](../Winding/JointAxis.lean#L18) |
| Prescribed particle labels, sign symmetry, and conditional winding | [`tagged_winding`](../Winding/TagMain.lean#L30), [`fixed_tags`](../Winding/TagFixed.lean#L26), [`Downstream.lean`](../scripts/Downstream.lean) |
| Volume-independent neutral macroscopic winding and per-cycle residuals | [`macro_winding`](../Winding/RouteMain.lean#L73), [`macro_cancellation`](../Winding/MacroStrong.lean#L25), [`residual_control`](../Winding/MacroRemainder.lean#L40) |
| Macroscopic-cycle-only self-winding moment and inverse-volume pair | [`macroscopic_moment`](../Winding/MacroUniform.lean#L69), [`macro_pair`](../Winding/MacroPair.lean#L16) |
| Uniform dimensionless winding (`WQ`) and fixed-parameter corollary (`W3`) | [`winding_uniform`](../Winding/Uniform.lean#L92), [`winding_fixed_of_uniform`](../Winding/Uniform.lean#L99) |
| Coexistence and uniform total-winding upper bound | [`joint_upper`](../Winding/Cancellation.lean#L85), [`total_point`](../Winding/Total.lean#L87) |
| Same-cycle probability and uniform self-winding lower bound | [`marked_lower`](../Winding/Uniform.lean#L72), [`uniform_lower`](../Winding/Uniform.lean#L79), [`Fit.uniform`](../Winding/Uniform.lean#L35) |
| Local single-cycle dominance uniform in $r$ | [`uniform_volume`](../Winding/UniformBox.lean#L42), [`uniform_cuts`](../Winding/UniformCut.lean#L22), [`prize`](../Winding/Prize.lean#L24) |
| Periodic belt propagation to continuous-time self moment | [`belt_positive`](../Winding/BeltRate.lean#L53), [`band_energy`](../Winding/Resistance.lean#L57), [`giant_from_box`](../Winding/BandLimit.lean#L53), [`current_from_box`](../Winding/BandLimit.lean#L66) |
| Continuous-time mesh limit with class-function weights | [`class_limit`](../Winding/MeshLimit.lean#L63), [`meshI_limit`](../Winding/MeshLimit.lean#L81), [`giant_central`](../Winding/ClassCycle.lean#L32) |
| Switch-flipping Dirichlet energy and two-cycle identity | [`forward_energy`](../Winding/ForwardEnergy.lean#L66), [`w34_kernel`](../Winding/ForwardSection.lean#L31), [`section_energy`](../Winding/SelectEnergy.lean#L72) |
| Continuous-time real-timestamp Gibbs measure and pure hop paths | [`timed_law`](../Winding/TimedLaw.lean#L24), [`timed_wq`](../Winding/TimedLaw.lean#L39), [`path_law`](../Winding/PathMeasure.lean#L44), [`ordered_wq`](../Winding/OrderedWQ.lean#L26) |
| Exact neutral counterflow and joint macroscopic-cycle cancellation | [`exact_cancellation`](../Winding/ExactCancellation.lean#L27), [`timed_cancellation`](../Winding/TimedCancellation.lean#L30), [`giant_cancellation`](../Winding/GiantCancellation.lean#L17) |

The upstream canonical Bose–Hubbard separation library (`Mott/` and
[`BaseSolution.lean`](../BaseSolution.lean)) is adapted from
[`mott-cycles-3d-lean`](https://github.com/takkyu2/mott-cycles-3d-lean)
(Apache-2.0) with two localized generalizations documented below: allowing a
larger fixed deletion budget $K_{\mathrm{del}} \ge 200000 + 3 v$ in
[`Mott/Sizing.lean`](../Mott/Sizing.lean) and restricting shadow preimage
counting to row boundaries in [`Mott/Brief.lean`](../Mott/Brief.lean),
[`Mott/ChooseCuts.lean`](../Mott/ChooseCuts.lean),
[`Mott/CutScale.lean`](../Mott/CutScale.lean), and
[`Mott/PlotLimit.lean`](../Mott/PlotLimit.lean). All upstream model definitions
and theorems are preserved intact, and no `Mott/` module imports any `Winding/`
module.

---

## 1. Model, continuous-time history measures, and full support

### 1.1. Physical Hamiltonians and discrete uniformized words

Let $\Lambda_L = (\mathbb{Z} / L\mathbb{Z})^3$ (`Mott.Site L`) be the periodic
cubic torus of side length $L \ge 1$ and volume $V = L^3$. Each site carries six
oriented nearest-neighbor edge labels (`Mott.Edge L`); for $L \ge 3$ these
correspond bijectively to ordered nearest-neighbor pairs at periodic $\ell^1$
distance $1$. The canonical occupation space `Mott.States L` retains all
nonnegative site occupations summing to $N = V = L^3$, with no local capacity
cutoff (`Mott.pile` exhibits configurations placing all $L^3$ bosons on a single
site).

Writing $V_0(x) = \sum_{y \in \Lambda_L} n_y(x)(n_y(x) - 1)/2$ for the on-site
interaction potential, the physical untwisted Hamiltonian
[`hamiltonian`](../Specification.lean#L107) and Peierls-twisted Hamiltonian
[`magnetic`](../Specification.lean#L113) equal $U$ times the dimensionless
operators `H L r` and `twistedH L r i φ`, where $r = t / U$ and $B = \beta U$
(so $B r = \beta t$). Shifting the labeled diagonal by $\lambda = B N^2$ yields
a nonnegative matrix-exponential series over finite ordered words
$\omega = (n, \sigma, x, w) \in \mathrm{Sample}\; L$, where $\sigma \in S_N$ is
the closing permutation, $x \in \Lambda_L^N$ is the initial labeled
configuration, and $w$ is a word of length $n$ consisting of waiting letters
(`none`) and real hops (`some (e, j)`). When $w$ carries $x$ legally to
$x_{\mathrm{end}} = x \circ \sigma$, its probability mass is

$$
\rho(\omega) = \frac{e^{-B N^2}}{N!\thinspace Z_L(r, B)\thinspace n!}
  \prod_{\ell = 1}^n k(x_{\ell - 1}, w_\ell),
$$

with $k = B (N^2 - V_0) \ge 0$ on a waiting letter and $k = B r$ on a legal real
hop (zero otherwise). [`Spec.gibbs`](../Winding/MeasureStatement.lean#L22)
packages $\sum_\omega \rho(\omega)\thinspace \delta_\omega$ as a Borel
probability measure on the discrete countable space `Sample L`
([`integral_law`](../Winding/Integrals.lean#L26)).

### 1.2. Eliminating waiting letters: pure-hop Duhamel integrals

Erasing waiting letters from a word $w$ (`record ω = (σ, x, v)`) leaves a pure
list $v$ of real hops (`Hop L = Edge L × Particle L`). Writing $x_e$ for the
configuration after a legal hop $e$, the physical-time Duhamel kernel
[`ordered`](../Winding/TimeStatement.lean#L34) is defined recursively by

$$
\mathcal{D}(\beta, x, \varnothing) = e^{-\beta U V_0(x)},
\qquad
\mathcal{D}(\beta, x, e :: v)
  = \int_0^\beta e^{-(\beta - u) U V_0(x)}\thinspace t\thinspace \mathcal{D}(u, x_e, v)\thinspace du
$$

when $e$ is legal from $x$, and $0$ otherwise. Grouping all length $n$ words
whose non-waiting subsequence equals $v$ defines coefficients $c_n(x, v)$
satisfying
$c_{n+1}(x, e :: v) = \eta_x c_n(x, e :: v) + t\thinspace \mathbf{1}_{\mathrm{legal}}\thinspace c_n(x_e, v)$
with $\eta_x = U (N^2 - V_0(x))$ and $\lvert c_n \rvert \le (U N^2 + t)^n$.
Termwise differentiation of $\sum_n c_n u^n / n!$ multiplied by the integrating
factor $e^{-\beta U V_0(x) - u \eta_x}$ cancels the waiting shift and proves
[`ordered_eq`](../Winding/Duhamel.lean#L57) by induction on the hop list length.
Imposing closure yields [`path_fiber`](../Winding/PathFiber.lean#L54): the total
`gibbs` mass of every fiber $\lbrace \omega \mid \mathrm{record}(\omega) = \pi \rbrace$
equals `pathMass U t β π` $= \mathcal{D}(\beta, x, v) / (N!\thinspace Z_L)$,
establishing [`ordered_time`](../Winding/OrderedTime.lean#L40) and
[`path_law`](../Winding/PathMeasure.lean#L44).

### 1.3. Continuous-time Gibbs measure with real hop timestamps

To retain all real hop times directly in the sample space,
[`Timed L`](../Winding/TimedStatement.lean#L24) forms the countable disjoint
union $\Sigma_{\pi : \mathrm{Path}\; L} (\mathrm{Fin}\; \lvert v \rvert \to \mathbb{R})$
with reference measure `timedBase L` assigning product Lebesgue measure to each
hop-count fiber (and unit mass to the empty list). Setting $u_0 = \beta$,
$u_{n+1} = 0$, and $x_j$ to the labeled configuration after the $j$-th hop, the
continuous density [`stampDensity`](../Winding/TimedStatement.lean#L35) equals

$$
f(\pi, u) = \frac{t^n}{N!\thinspace Z_L(t / U, \beta U)}
  \exp\!\left(
    -U \sum_{j = 0}^n (u_j - u_{j + 1}) V_0(x_j)
  \right)
$$

whenever $\pi$ is legal and closed and $\beta > u_1 > \dots > u_n > 0$ (where
$\beta - u_j$ is the elapsed imaginary time of hop $j$), and $0$ otherwise.
Applying Tonelli's theorem inductively via coordinate peeling
([`clock_integral`](../Winding/ClockIntegral.lean#L39)) shows that integrating
$f$ over the open time simplex reproduces `pathMass U t β π`. Pushing
`timedGibbs` forward along the time-forgetting projection `Sigma.fst` recovers
`pathGibbs` ([`forget_map`](../Winding/StampProjection.lean#L29)), proves
`IsProbabilityMeasure (timedGibbs L U t β)`
([`timed_probability`](../Winding/StampProjection.lean#L44)), characterizes the
exact positive-density support (`admissible β z ∧ (0 < t ∨ v = [])`,
[`positive_stamp_iff`](../Winding/StampPositive.lean#L30)), and transfers all
winding moments and cycle characters
([`timed_moments`](../Winding/StampTransfer.lean#L49),
[`timed_law`](../Winding/TimedLaw.lean#L24)).

### 1.4. Cycle decomposition, twist curvature, and full winding support

The distinct orbits [`cycles σ`](../Winding/Observable.lean#L21) partition all
$N$ particle labels (including fixed points). Along any positive-density
history, summing signed microscopic displacements of all labels in a cycle
$\mathcal{C}$ cancels all endpoint coordinate differences, giving an exact
integer multiple of $L$: $\mathrm{lift}(w, i, \mathcal{C}) = L\thinspace W_{\mathcal{C}, i}$
with $\sum_{\mathcal{C}} W_{\mathcal{C}, i} = W_i$. Set
$S_i := \sum_{\mathcal{C}} W_{\mathcal{C}, i}^2$ (`withinCycle` / `pathSelf`),
so that $I_L = \mathbb{E}[S_i]$. Exponential moments of
$\sum_{\mathcal{C}} \lvert W_{\mathcal{C}, i} \rvert$ are integrable for every
real exponent, guaranteeing absolute integrability of the ordered cross-cycle
product `betweenCycles` and the exact cycle-character identity

$$
\int \prod_{\mathcal{C}} e^{\mathrm{i} \varphi W_{\mathcal{C}, i}}\thinspace d\mu
  = \frac{\mathrm{Tr}\thinspace e^{-\beta H_i(\varphi)}}{Z_L(r, B)}
$$

([`full_character`](../Winding/Identification.lean#L39),
[`identification`](../Winding/Identification.lean#L55)). Differentiating twice
at $\varphi = 0$ yields $F_{i, L}'(0) = 0$ and
$I_L + J_L = \mathbb{E}[W_i^2] = \beta F_{i, L}''(0) = \beta L \Upsilon_{i, L}$
([`physical_finite`](../Winding/Direct.lean#L72)).

Moreover, whenever $t > 0$, greedily reducing the sum of label distances
constructs a legal closed hop path realizing any initial configuration $x$ and
permutation $\sigma$ ([`reachable`](../Winding/LegalPaths.lean#L50)); appending
independent coordinate-axis tours on one representative per cycle realizes every
prescribed assignment of integer winding 3-vectors with strictly positive mass
([`prescribed_sample`](../Winding/Prescribed.lean#L26),
[`full_support`](../Solution.lean#L288)). In particular $I_L > 0$,
$I_L + J_L > 0$, and $\Upsilon_{i, L} > 0$ in every finite volume, and for
$L \ge 2$ every initial configuration $x$ admits identity-permutation witnesses
that are simultaneously neutral-opposed along all three axes as well as
zero-winding neutral witnesses
([`neutral_examples`](../Winding/NeutralWitness.lean#L16)).

---

## 2. Quadratic jet transfer matrices and class-weighted mesh limits

To transfer per-cycle squared winding lower bounds from the discrete-time
routing films of `Mott/` to continuous time at each fixed $(L, m, \Delta\tau, r)$
with $B = (m + 1) \Delta\tau$ and microstep width $\Delta\tau / (n + 1)$,
[`Transport.jet`](../Winding/Transport.lean#L24) embeds the additive group
$(\mathbb{R}, +)$ into $3 \times 3$ upper-triangular matrices:

$$
T(x) = \begin{pmatrix} 1 & x & x^2 \\ 0 & 1 & 2 x \\ 0 & 0 & 1 \end{pmatrix},
\qquad
T(x + y) = T(x)\thinspace T(y).
$$

Fixing an initial subset $\mathcal{C}$ of particle labels, each layer transfer
matrix accumulates only the signed displacement of lines originating in
$\mathcal{C}$, carrying a slot-permutation frame so that the tracked subset
never changes. After closing all layers by a terminal permutation $\sigma$,
summing the $(0, 2)$ entry over all subsets $\mathcal{C} \in \mathrm{cycles}(\sigma)$
extracts $S_i = \sum_{\mathcal{C}} W_{\mathcal{C}, i}^2$ directly. Passing to
the matrix-exponential limit $n \to \infty$ yields
[`meshI_limit`](../Winding/MeshLimit.lean#L81):

$$
\lim_{n \to \infty} I^{\mathrm{mesh}}_{L, K_{\mathrm{cap}}, n, m}(h, r, \Delta\tau) = I_L(r, B),
$$

with invariance under the auxiliary chemical potential $h$ at unit filling (for
any occupation capacity $K_{\mathrm{cap}} \ge L^3$).

Crucially, relabeling particles by $\tau$ conjugates the closing permutation
$\sigma \mapsto \tau^{-1} \sigma \tau$. Consequently, any conjugacy-invariant
function $g(\sigma)$ factors cleanly out of the labeled sum, proving
[`class_limit`](../Winding/MeshLimit.lean#L63): the same continuous-time limit
holds after weighting both sides by $g(\sigma)$. Specializing to the indicator
of $G_\xi = \lbrace \max_{\mathcal{C}} \lvert \mathcal{C} \rvert > \xi N \rbrace$
([`giant_central`](../Winding/ClassCycle.lean#L32)) carries size-restricted
self-winding lower bounds directly into continuous time without requiring
continuity of any distribution at the threshold $\xi$.

---

## 3. Switch-flipping Dirichlet energy and two-cycle identity

Conditioning a discrete-time routing film on its occupation profile and residual
wiring isolates a finite family of independent fair binary switches
(`Switches.Built`) whose outputs carry fixed input displacements $\Delta(x)$.
Rather than differentiating a determinant, we compute the cross-cycle
contribution by flipping individual switches.

For a wire subset $\mathcal{O}$ and marked wire $e_0 \in \mathcal{O}$, set
$\tilde{q}(x) = \Delta(x) - \mathbf 1_{x = e_0} \sum_{y \in \mathcal{O}} \Delta(y)$
so $\sum_{x \in \mathcal{O}} \tilde{q}(x) = 0$. Define
[`voltage`](../Winding/Daughter.lean#L24) on a switch realization as: (1) the
cumulative sum of $\tilde{q}$ around $\mathcal{O}$ if $\mathcal{O}$ forms a
single cycle, (2) the constant sum $\sum_{\mathcal{C}'} \tilde{q}$ on the
daughter cycle $\mathcal{C}'$ not containing $e_0$ if $\mathcal{O}$ splits into
two cycles, and (3) zero otherwise. Flipping any internal switch with both
inputs in $\mathcal{O}$ leaves the difference of outgoing voltages unchanged
([`contrast_flip`](../Winding/Daughter.lean#L102)). Normalizing the expected
voltage by the single-cycle probability $p_{\mathrm{single}}(\mathcal{O})$ gives
a potential $v_{\mathrm{cond}}(x) = \mathbb{E}[\mathrm{voltage}(x)] / p_{\mathrm{single}}(\mathcal{O})$
and current $j = v_{\mathrm{cond}} + \tilde{q}$ whose internal switch
dissipation satisfies

$$
\mathcal{E}(\mathcal{O}, e_0)
  := \sum_{\text{internal switches }(x, y)} \frac{(j(x) - j(y))^2}{2}
  = \sum_{x \in \mathcal{O}} \bigl(2 \tilde{q}(x) v_{\mathrm{cond}}(x) + \tilde{q}(x)^2\bigr).
$$

Multiplying back by $p_{\mathrm{single}}(\mathcal{O})$ makes the single-cycle
contribution telescope to zero, leaving exactly
$2 (\sum_{\mathcal{C}'} \Delta)^2$ on two-cycle splittings
([`revenue_sum`](../Winding/Marked.lean#L25),
[`marked_identity`](../Winding/Marked.lean#L61)).

Let $M_{xy}$ be the conditional transition matrix on $\mathcal{O}$ given that
$\mathcal{O}$ is closed (`closedKernel`). Because $j$ satisfies the adjoint
identity
$\sum_{x \in \mathcal{O}} j(x) ((I - M) \phi)(x) = \sum_{x \in \mathcal{O}} \tilde{q}(x) \phi(x)$
for every $\phi$, the row Poisson equation $(I - M) \phi = \tilde{q}$ admits a
solution unique up to an additive constant on $\mathcal{O}$, and every solution
evaluates the forward Dirichlet energy to $\mathcal{E}(\mathcal{O}, e_0)$
([`forward_energy`](../Winding/ForwardEnergy.lean#L66)):

$$
\sum_{x, y \in \mathcal{O}} M_{xy} \bigl(\tilde{q}(x) + \phi(y) - \phi(x)\bigr)^2
  = \mathcal{E}(\mathcal{O}, e_0).
$$

Two disjoint cycles $\mathcal{C}, \mathcal{C}'$ can merge into a single
realizable cycle if and only if $M$ on $\mathcal{C} \cup \mathcal{C}'$ is
irreducible ([`pair_irreducible`](../Winding/ClosedKernel.lean#L84)). Averaging
over a section $E$ of size $N$ with $k_{\mathcal{C}} = \lvert E \cap \mathcal{C} \rvert$
establishes [`w34_kernel`](../Winding/ForwardSection.lean#L31):

$$
\frac{1}{N} \mathbb{E}_{\mathrm{coins}} \sum_{e_0 \in E} \mathcal{E}(\mathcal{O}_{e_0}, e_0)
  = \frac{2}{N} \mathbb{E}_{\mathrm{coins}}
      \sum_{\mathcal{C}} k_{\mathcal{C}}
        \sum_{\mathcal{C}' \ne \mathcal{C}:\thinspace \mathrm{irr}(\mathcal{C} \cup \mathcal{C}')}
          W_{\mathcal{C}'}^2
  \le 2\thinspace \mathbb{E}_{\mathrm{coins}}
      \sum_{\mathcal{C}} \left(1 - \frac{k_{\mathcal{C}}}{N}\right) W_{\mathcal{C}}^2.
$$

Moreover, imposing the wire-set size filter
$F_\xi = \lbrace \lvert E \cap \mathcal{O} \rvert > 2 \xi N \rbrace$ on the
left-hand side forces $k_{\mathcal{C}} > \xi N$ or $k_{\mathcal{C}'} > \xi N$ on
every two-cycle pair $\mathcal{O} = \mathcal{C} \cup \mathcal{C}'$ on the
right-hand side, implying $G_\xi$ in either case
([`marked_select`](../Winding/SelectEnergy.lean#L20),
[`section_energy`](../Winding/SelectEnergy.lean#L72)):

$$
\mathbb{E}_{\mathrm{coins}}\bigl[\mathbf{1}_{F_\xi}\thinspace \mathcal{E}(\mathcal{O}, e_0)\bigr]
  \le 2\thinspace \mathbb{E}_{\mathrm{coins}}\!\left[
    \mathbf{1}_{G_\xi} \sum_{\mathcal{C}'} W_{\mathcal{C}'}^2
  \right].
$$

---

## 4. Local single-cycle dominance uniform in the hopping ratio

Rather than invoking a Poisson–Dirichlet limit law or split-and-merge uniqueness
to force a near-full cycle, we obtain a finite-volume local dominance bound
directly from finite-step merging. Fixing spatial radix $b_0 = 2^g$ ($g \ge 4096$)
and base box side $H$, every sufficiently large integer $L$ admits
$z = b_0^{u_{\mathrm{rad}}}$ with $2^{z^{208}} \le L$ and
$L^{12} \le 2^{z^{210}}$. Inside a macroscopic subcube of side in
$[L / (6 b_0), L / 6]$ and volume $V_{\mathrm{sub}} = \ell.\mathrm{space}$
(satisfying $L^3 \le (6 b_0)^3 V_{\mathrm{sub}}$), draw a large box of side
$H z^{212}$ uniformly.

1. **Arc-Gram kernel and finite merge budget.** For a finite marker set $E$, the
   single-transposition drift of the number of cycles meeting $E$ equals
   $2\thinspace \mathbf 1_{\mathrm{same\ marked\ cycle}} - \mathbf 1_{\mathrm{both\ marked}} - \mathbf 1_{\mathrm{same\ marked\ arc}}$.
   Subtracting this drift from twice the same-cycle indicator yields a
   positive-semidefinite Gram kernel
   ([`score_gram`](../Winding/PositiveKernel.lean#L66)). Controlling short-arc
   and unmarked-cycle errors gives a covering by at most $m_{\max}$ markers;
   letting $\pi_{j}$ be the probability that at most $j$ markers cover at
   least $1 - \zeta$ of the large box while each holds fraction at least $\tau$
   in the companion small box (side $H z^{204}$), one-step swap balance with
   error $\eta_{\mathrm{swap}}$ yields
   $\tau^2 (\pi_{j+1} - \pi_{j})^2 \le m_{\max}^4 (\pi_{j} + \eta_{\mathrm{swap}})$.
   Iterating down from $\pi_{m_{\max}} \ge 1 / 2$ produces a positive lower
   bound on $\pi_1$ ([`merge_budget`](../Winding/Share.lean#L88)) and a
   preselected label $a_0$ whose cycle covers at least $1 - \zeta$ of the random
   large box with probability $\gamma(s) > 0$
   ([`prize`](../Winding/Prize.lean#L24)).
2. **Uniformity as $r \downarrow 0$.** Two modifications eliminate all
   $r^{-1}$-dependence from the spatial volume threshold
   ([`uniform_volume`](../Winding/UniformBox.lean#L42)):
   - In [`Mott/Brief.lean`](../Mott/Brief.lean), preimage counting from
     absorbing pins is restricted to row boundaries, removing the diverging
     clock-row length from the shadow preimage bound (`rush_bound` in
     [`Mott/CutScale.lean`](../Mott/CutScale.lean)).
   - In [`uniform_cuts`](../Winding/UniformCut.lean#L22), local transposition
     tests switch automatically between labeled two-paths when $r \ge z^{-512}$
     and genuine two-hop neighbor exchanges when $r \le z^{-512}$. In the
     small $r$ branch ($r^2 \le u_{\ast} = z^{-1024}$), summing single two-hop
     exchanges (each carrying weight $\ge e^{-4} r^2$, including the
     intermediate doublon cost) over $k$ blocks with $k r^2 \ge u_{\ast}$
     yields uniform block weight $\ge u_{\ast} / 128$
     ([`block_lower`](../Winding/SwapBlocks.lean#L27)), while controlling mean
     hop count and energy bounds the one-step canonical drift uniformly in $r$
     ([`exchange_drift`](../Winding/ExchangeDrift.lean#L58)).
3. **Macroscopic-cycle fraction and size-selected box mass.** Averaging the
   large-box coverage over box positions gives $P_{2, L} + L^{-3} \ge \Gamma^2$
   with $\Gamma = (1 - \zeta) \gamma / (6 b_0)^3$
   ([`LargeBox.pair_bound`](../Winding/BoxMass.lean#L109)). Setting
   $d_{\mathrm{pair}} = \min(1, \Gamma^2 / 4)$ and using
   $P_{2, L} \le d_{\mathrm{pair}} + \Pr(G_{d_{\mathrm{pair}}})$
   ([`giant_bound`](../Winding/Giant.lean#L68)) once $L^{-3} \le d_{\mathrm{pair}}$
   yields $P_{2, L} \ge d_{\mathrm{pair}}$ and
   $\Pr(\max_{\mathcal{C}} \lvert \mathcal{C} \rvert > d_{\mathrm{pair}} L^3) \ge d_{\mathrm{pair}}$.
   Moreover, writing $u_{a_0}$ for the box-averaged coverage indicator of label
   $a_0$, every history satisfies
   $(1 - \zeta) u_{a_0} \le \lvert \mathcal C_{a_0} \rvert / V_{\mathrm{sub}}$
   ([`root_fraction`](../Winding/BoxMass.lean#L32)). Taking $\xi = \Gamma / 4$
   leaves
   $\mathbb E_{\mathrm{mesh}}[\mathbf 1_{\lbrace \lvert \mathcal C_{a_0} \rvert > 2 \xi N \rbrace} u_{a_0}] \ge \gamma / 2$
   ([`LargeBox.mark`](../Winding/BoxMass.lean#L67)), matching the filter $F_\xi$
   of Section 3.

---

## 5. Sparse-anchor induction and periodic belt relay

To link the local macrobox event into a global periodic strip across the torus
for **every** sufficiently large integer $L$ (with no divisibility constraint),
we propagate the same marked cycle through overlapping translated charts:

1. [`sparse_avoid`](../Winding/Bootstrap.lean#L74) bounds the probability that
   every label in a test set $T$ avoids a sparse family of time-zero absorbing
   anchors (plus arbitrary additional pins) by $\varepsilon^{\lvert T \rvert}$,
   using a separate unpinned box family for row-to-row transport comparison.
2. Stratified sampling selects anchor diagonals without conditioning on the
   macrobox event; a binary-tree defect extraction across scales $b_0^{k^2 + k}$
   controls top-scale physical and switch failures by $8^{-\mathrm{capacity}}$
   ([`plot_rate`](../Winding/PlotRisk.lean#L96)).
3. Starting from the macrobox event, $J_* = 48 b_0$ overlapping coordinate
   shifts wrap completely around each torus axis
   ([`charts_cover`](../Winding/OverlapSize.lean#L107)), preserving the exact
   same root label and realized circuit across chart transitions.
4. Because the failure budget $(4 J_* + 15) / z$ is bounded unconditionally,
   any history indicator $\mathbf 1_{F}$ passes straight from the seed to the
   full periodic belt ([`conditional_belt`](../Winding/Belt.lean#L60),
   [`belt_positive`](../Winding/BeltRate.lean#L53)): whenever
   $\mathbb E[\mathbf 1_{F} u_{a_0}] \ge \eta$, raising $L_0(s)$
   yields $\Pr(F \cap \lbrace \mathrm{periodic\ belt\ holds} \rbrace) \ge \eta / 2$
   along each axis (applied with $\eta = \gamma$ unconditionally and
   $\eta = \gamma / 2$ for $F = F_{\xi}$).

---

## 6. Defective-grid discrete Stokes bound and linear self-winding

On the belt event, each site $x$ selects a chart-independent singly occupied
representative in its local neighborhood carrying the extended conditional
voltage $v_{\mathrm{ext}}(x)$ from Section 3. Comparing nearest neighbors via
the local contact graph bounds voltage increments around the periodic seam by
localized switch dissipation ([`local_edge`](../Winding/LocalEdge.lean#L52)):

$$
\bigl(v_{\mathrm{ext}}(x) - v_{\mathrm{ext}}(y) + \mathrm{seam}_i(x, y)\bigr)^2 \le P(x),
\qquad
\sum_x P(x) \le T_s\thinspace \bigl[4 (8 H + 1)\bigr]^3\thinspace \mathcal{E}(\mathcal{O}, e_0),
$$

where $T_s$ (`travelCost ℓ.B ℓ.a`) depends only on $s$ (never on $r^{-1}$ or the
time-mesh refinement).

Define a primal-site `tariff` equal to $1$ when every site within distance $2$
admits the local voltage comparison and $0$ otherwise. Excising repeated visits
to the same defect cluster ([`excise`](../Winding/Prune.lean#L23)) gives a
hierarchical dual crossing estimate ([`passage`](../Winding/Prune.lean#L73)),
extended across a strip of transverse width $W_{\mathrm{strip}}$ by
[`crossing_estimate`](../Winding/Tariff.lean#L92) with fare multiplier $3$ and
additive defect slack $\mathrm{extent}(H, b_0, n_{\mathrm{top}}) \le W_{\mathrm{strip}} / 16384$.
Setting the dual height $\psi_{\mathrm{dual}}$ to the minimum-tariff path cost
from the bottom transverse edge truncated at $\lfloor W_{\mathrm{strip}} / 4 \rfloor$
gives $\psi_{\mathrm{dual}} = 0$ on the bottom edge,
$\psi_{\mathrm{dual}} = \lfloor W_{\mathrm{strip}} / 4 \rfloor$ on the top
edge, and increments bounded by `tariff`
([`height_step`](../Winding/Height.lean#L58),
[`height_top`](../Winding/Height.lean#L79)).

Summing primal differences of $v_{\mathrm{ext}}$ plus the periodic seam jump
against dual differences of $\psi_{\mathrm{dual}}$ on each 2D cross-section
annihilates all
$v_{\mathrm{ext}}$ terms by longitudinal periodicity and transverse boundary
conditions, leaving precisely the top height across the seam
([`stokes`](../Winding/Stokes.lean#L43)). Cauchy–Schwarz across each slice and
summation over all $W_{\mathrm{strip}}$ disjoint parallel slices with
$L \le 48 b_0 W_{\mathrm{strip}}$
([`one_slice`](../Winding/ParallelSlices.lean#L28),
[`linear`](../Winding/ParallelSlices.lean#L66)) yields

$$
L \le R_*\thinspace \mathcal{E}(\mathcal{O}, e_0),
\qquad
R_* = 256 (48 b_0)^2 T_s \bigl[4 (8 H + 1)\bigr]^3
$$

pointwise on the belt event ([`band_energy`](../Winding/Resistance.lean#L57)).
Taking expectations over the routing film and combining with Section 3 gives

$$
\frac{\gamma L}{4}
  \le R_*\thinspace \mathbb{E}_{\mathrm{mesh}}\bigl[\mathbf{1}_{F_\xi}\thinspace \mathcal{E}(\mathcal{O}, e_0)\bigr]
  \le 2 R_*\thinspace \mathbb{E}_{\mathrm{mesh}}\!\left[\mathbf{1}_{G_\xi} \sum_{\mathcal{C}'} W_{\mathcal{C}', i}^2\right].
$$

Passing to the continuous-time limit via [`class_limit`](../Winding/MeshLimit.lean#L63)
([`from_band`](../Winding/BandLimit.lean#L28),
[`giant_from_box`](../Winding/BandLimit.lean#L53)) establishes
$\mathbb E[\mathbf 1_{G_\xi} S_i] \ge a L$ with
$a = \gamma / (8 R_{\ast}) > 0$. Selecting the master clock scale
$z_s = 2^{\kappa_0}$ with $z_s^{100000} \le s \le z_s^{100001}$
([`at_all_temperatures`](../Winding/FixedRatio.lean#L61)) and fixing
$K_{\mathrm{del}} \ge 200000 + 3 v$ with precision hierarchy
`factor b₀ = 16^(3 * chartCount b₀ + 1)` in
[`Winding/ScaleChoice.lean`](../Winding/ScaleChoice.lean#L28) (accommodating up
to $3 J_*$ chart steps across all three spatial directions) produces
[`Fit.uniform`](../Winding/Uniform.lean#L35),
[`marked_lower`](../Winding/Uniform.lean#L72), and
[`uniform_lower`](../Winding/Uniform.lean#L79).

---

## 7. Temperature-uniform canonical projection and total-winding upper bound

Because $B = \beta U = s / (2 r^2)$ diverges as $r \downarrow 0$ at fixed $s$,
the fixed $r$ canonical projection of `Mott/` (which relied only on stationary
vacancies) must be upgraded uniformly in $r$. Decomposing each routing film into
compatible connected active components $\gamma$ of excess charge $Q(\gamma)$ and
centering with $\lvert h \rvert \le 1/8$ so that $\mathbb{E}[\sum_\gamma Q(\gamma)] = 0$,
the mean absolute charge $a_Q = \mathbb{E}[\sum_\gamma \lvert Q(\gamma) \rvert]$
satisfies $L^3 e^{-B(17/32 - \lvert h \rvert)} \le a_Q \le L^3$. Writing
$\lvert \mathrm{ban}(\gamma) \rvert$ for the number of spacetime cells forbidden
by incompatibility with $\gamma$, assigning each component cost
$\lvert Q(\gamma) \rvert (\lvert Q(\gamma) \rvert + 16 \lvert \mathrm{ban}(\gamma) \rvert / B)$
bounds the contribution of multiply charged components or components with
support exceeding $B$ by $a_Q / 4$:

- When $\sqrt{a_Q}$ is below a universal cutoff, erasing all charged components
  directly bounds $Z_{\mathrm{all}} / Z_0$.
- When $\sqrt{a_Q}$ is large, taking **all** components of charge $-1$ and
  support at most $B$ as insertion/deletion candidates yields mean candidate
  count $\ge a_Q / 4$ and bounds both the total-charge variance and the
  candidate-count variance by $146 a_Q$ (via the mean component fee bound
  $\le 146 a_Q$), enabling single-step sector slides
  ([`all_slides`](../Winding/Insertion.lean#L52),
  [`intensity_comparison`](../Winding/Compare.lean#L91)).

Both regimes combine in [`Dilute.uniform_sectors`](../Winding/Projection.lean#L104)
to give a temperature- and $r$-independent constant $D_{\mathrm{proj}}$
([`Mott.Catalogue.comparison`](../Winding/Compare.lean#L69)) with
$Z_{q_{\mathrm{sec}}} \le D_{\mathrm{proj}} Z_0$ for every
$q_{\mathrm{sec}} \in \mathbb{Z}$ and
$Z_{\mathrm{all}} \le D_{\mathrm{proj}} \sqrt{L^3} Z_0$.

Under real displacement tilting $e^{\lambda \thinspace \mathrm{step}(e, i)}$
($\lvert \lambda \rvert \le 3$), any closed component whose weight changes must
have support at least $L$ and at least two real hops. Rescaling
$0 < r \le r_{\ast} = e^{-131} / 1536$ recovers a factor $(r / r_{\ast})^2$
on every such component ([`tilt_grade`](../Winding/TiltGrade.lean#L25),
[`change_sum`](../Winding/TiltGrade.lean#L73)), canceling the diverging layer
count $m + 1 = s / (2 r^2 \Delta\tau) \le s / (1024 r^2) \le s / r^2$ so the
total changed activity is at most $(s / r_{\ast}^2) L^3 e^{-L} \le 1/2$ for
$L \ge 48 s / r_{\ast}^2$. Combining the uniform sector comparison with
[`Mott.W₂_le_tilt`](../Mott/TiltBound.lean#L43) proves
[`total_point`](../Winding/Total.lean#L87): for all $s \ge 2048$,
$0 < r \le r_{\ast}$, and $L \ge \max(3, 48 s / r_{\ast}^2)$,

$$
0 \le I_L + J_L \le 4 D_{\mathrm{proj}} e^{-L}.
$$

Combining this universal exponential upper bound ($C = 4 D_{\mathrm{proj}}$)
with the uniform self lower bound and
[`Mott.separation3D`](../BaseSolution.lean#L168)
([`joint_upper`](../Winding/Cancellation.lean#L85),
[`ratio_interval`](../Winding/Quantitative.lean#L18),
[`winding_uniform`](../Winding/Uniform.lean#L92)) yields `wq`, `uniform`, `w3`,
`fixed_parameters`, `physical_limits`, `ordered_wq`, and `timed_wq`.

---

## 8. Real-hop exponential moment and exact neutral counterflow

Counting only real hops $H_{\mathrm{hop}}$ (ignoring waiting letters) and
applying a vacancy-weighted similarity transform $(512 r)^{\#\text{holes}}$ to
bound tilted row sums proves [`hop_moment`](../Winding/HopTail.lean#L85) for
$512 r \le 1$:

$$
\mathbb{E}\bigl[(2 e)^{H_{\mathrm{hop}}}\bigr] \le \exp\bigl((2 + 10000 s) L^3\bigr).
$$

Since $S_i = \sum_{\mathcal{C}} W_{\mathcal{C}, i}^2 \le (H_{\mathrm{hop}} / L)^2$
([`bound_within`](../Winding/Opposed.lean#L47)), setting
$M_s = [2 (3 + 10000 s)]^2$ (`baseCost s`) yields, for every event $E$,
[`event_bound`](../Winding/EventSums.lean#L66):

$$
\int_E S_i\thinspace d\mu \le M_s L^4\thinspace \mu(E) + 4 e^{-L}.
$$

By integrality of $W_1, W_2, W_3$ and Section 7, the probability that any axis
has nonzero total winding is at most $3 C e^{-L}$
([`nonneutral_sum`](../Winding/EventSums.lean#L31)). On the neutral event
$W_1 = W_2 = W_3 = 0$, either $S_i = 0$ or there exist two distinct cycles with
strictly opposite signs along axis $i$
([`neutral_missing`](../Winding/Opposed.lean#L59)). Denoting the latter event by
$A_i$ and setting $Q_i = \int_{A_i} S_i\thinspace d\mu$ and
$D_i = \int_{A_i} \sum_{\mathcal{C} \ne \mathcal{D}} W_{\mathcal{C}, i} W_{\mathcal{D}, i}\thinspace d\mu$,
we obtain $0 \le I_L - Q_i \le K L^4 e^{-L}$ with $K = 3 C M_s + 4$,
$Q_i \ge a L / 2$, $\mu(A_i) \ge a / (4 M_s L^3)$, pointwise exact cancellation
$D_i = -Q_i$ on $A_i$, and $\lvert J_L - D_i \rvert \le (K + C) L^4 e^{-L}$
([`exact_cancellation`](../Winding/ExactCancellation.lean#L27),
[`exact_opposite`](../Winding/TimedEvent.lean#L65),
[`timed_cancellation`](../Winding/TimedCancellation.lean#L30)).

---

## 9. Simultaneous macroscopic cycle and exact winding cancellation

Taking $d = \min(d_{\mathrm{pair}}, \Gamma / 4)$ (the minimum of the
macroscopic-cycle threshold from Section 4 and the size-selection threshold
$\xi = \Gamma / 4$), set
$G = G_d = \lbrace \max_{\mathcal{C}} \lvert \mathcal{C} \rvert > d L^3 \rbrace$.
Since $G_d \supseteq G_\xi$, transferring the size-selected lower bound from
Section 6 onto `timedGibbs`
([`selected_integral`](../Winding/GiantIntegrals.lean#L34)) gives
$I_G = \int_G S_i\thinspace d\mu \ge a L$ alongside $P_{2, L} \ge d$ and
$\mu(G) \ge d$. Pointwise nonnegativity of $W_i^2$ yields
$0 \le I_G + J_G = \int_G W_i^2\thinspace d\mu \le I_L + J_L \le C e^{-L}$
([`restrict_total`](../Winding/RestrictedSplit.lean#L50)), giving
$J_G / L \le -a / 2$ and $0 \le 1 + J_G / I_G \le C e^{-L} / (a L)$.
Restricting further to $G \cap A_i$, monotonicity of the nonnegative integrand
$S_i$ implies
$0 \le I_G - Q_{G, i} = \int_{G \setminus A_i} S_i\thinspace d\mu \le I_L - Q_i \le K L^4 e^{-L}$,
hence $Q_{G, i} \ge a L / 2$, $D_{G, i} = -Q_{G, i}$,
$\lvert J_G - D_{G, i} \rvert \le (K + C) L^4 e^{-L}$, and applying
[`event_bound`](../Winding/EventSums.lean#L66) to $G \cap A_i$ yields
$\mu(G \cap A_i) \ge a / (4 M_s L^3)$
([`on_giant`](../Winding/OnGiant.lean#L19),
[`giant_cancellation`](../Winding/GiantCancellation.lean#L17)).

---

## 10. Macroscopic-cycle-only self-winding moment

Sections 3–9 bounded the full self-winding $S_i$ on histories containing a
macroscopic cycle, without restricting the squared-winding sum itself to
macroscopic cycles. To filter out short cycles **before** summing squared
windings, assign mass $1 / V$ to each time-zero particle label so that every
cycle $\mathcal{C}$ has mass fraction
$\mathrm{wt}(\mathcal{C}) = \lvert \mathcal{C} \rvert / V$.

1. **Size-filtered finite-circuit probe.** On the conditioned fair-switch
   circuit, replace the bare voltage by a support-dependent trial field that
   assigns zero weight to any daughter cycle with $\mathrm{wt} < \delta$ and
   bounds the additional quadratic cost incurred when merging two cycles shifts
   the certificate weight ([`probe_moment`](../Winding/ProbeMoment.lean#L43)).
2. **Hierarchical defect-path accounting.** Constructing local road certificates
   across all charts requires ruling out auxiliary paths of step size at most
   $4 H$ along which fewer than $1 / 8$ of the visited sites pass the local
   safety check (so more than $7 / 8$ fail). Decomposing scales
   at $\ell_k = b_0^{\max(0, 4 k - 3)}$ and density thresholds
   $\theta_k = 1 / 4 - 1 / (16 \cdot 2^k)$, hierarchical witness extraction
   bounds the total failure cost across all charts by
   $(J_* + 1) \cdot 8 \cdot 23^3 L^3$
   ([`budget`](../Winding/PathCost.lean#L61),
   [`all_fees`](../Winding/PathCost.lean#L66)).
3. **Continuous-time transfer and inverse-volume same-cycle bound.** Optimizing
   the trial-field multiplier and transferring the size-filtered expectation
   from discrete meshes to `timedGibbs` via
   [`macro_from_mesh`](../Winding/CertTime.lean#L18) and
   [`macro_integral`](../Winding/RecordTime.lean#L55) proves
   [`macroscopic_moment`](../Winding/MacroUniform.lean#L69) (`macro_moment`):
   $\mathbb{E}[S_{\delta, i}] \ge a L$ with $\delta = \xi / 3$. Since at most
   $1 / \delta$ cycles can satisfy $\lvert \mathcal{C} \rvert \ge \delta L^3$,
   setting $b = \sqrt{a \delta / 4}$ caps the contribution of macroscopic cycles
   with $\lvert W_{\mathcal{C}, i} \rvert < b \sqrt{L}$ by $a L / 4$
   ([`below_sqrt`](../Winding/MacroPairPoint.lean#L19),
   [`opposed_gain`](../Winding/MacroLoss.lean#L30)), while the non-neutral
   complement contributes at most $O_s(L^4 e^{-L})$, establishing the
   intermediate inverse-volume same-cycle neutral theorem
   [`macro_pair`](../Winding/MacroPair.lean#L16) with exact cancellation
   $\int_{E_i} D_{\delta, i}\thinspace d\mu = -\int_{E_i} S_{\delta, i}\thinspace d\mu$
   ([`neutral_pair`](../Winding/MacroPairPoint.lean#L33)).

---

## 11. Fourth-moment split resistance and volume-independent same-cycle probability

An expectation lower bound $\mathbb{E}[S_{\delta, i}] \ge a L$ alone cannot rule
out a rare-event concentration, such as winding of order $L$ on an event of
probability $O(L^{-3})$. To obtain a **volume-independent** positive
probability $\mu(E_i) \ge p > 0$, we replace the unbounded quadratic observable
with a bounded dyadic response controlled by a fourth-moment switch inequality:

1. **Fourth-moment split-resistance inequality.** On a realizable single-cycle
   parent wire set $T$ with marked root $e_0$, let $h_j$ be the half-difference
   of the entering current $j = v_{\mathrm{cond}} + \tilde{q}$ (from Section 3)
   across the two inputs of internal switch $j$, so that
   $H_T = \sum_j h_j^2 = \mathcal{E}(T, e_0) / 2$ is half the parent Dirichlet
   energy, and let $\mathbb E_2[\thinspace \cdot \thinspace]$ denote the sum over
   two-cycle splittings divided by the single-cycle weight. Switch-flipping
   isometry gives $\mathbb E_2[Y^2] = H_T$, while weighting each switch by the
   split resistance between $e_0$ and its two inputs yields the fourth-moment
   bound $\mathbb E_2[Y^4] \le 6 H_T E_T$
   ([`free_fourth`](../Winding/SectorFourth.lean#L47)). Whenever
   $E_T \le K_{\mathrm{res}} H_T$, Paley–Zygmund truncation retains at least
   half of the second-moment weight on the bounded region
   $Y^2 \le 12 K_{\mathrm{res}} H_T$.
2. **Dyadic bounded response.** Across dyadic scales
   $d_{\mathrm{scale}} = L, 2 L, 4 L, \dots$, set
   $F_{d_{\mathrm{scale}}}(w) = \sqrt{d_{\mathrm{scale}}}\thinspace w / (d_{\mathrm{scale}} + w^2)$,
   which satisfies $\sum_{d_{\mathrm{scale}}} F_{d_{\mathrm{scale}}}(w)^2 \le \min(2, 4 w^2 / L)$.
   Weighting parent sets by a monotone local-test weight $\chi(T) \in [0, 1]$
   whose positive support ensures $E_T \le K_{\mathrm{res}} H_T$ (via
   hierarchical shell resistance bounds and single-window dipole comparison)
   and controlling the quadratic merge variation of $\chi$ gives an exact
   circuit response identity ([`response_eq`](../Winding/DetectResponse.lean#L44)).
   Choosing the fourth-moment cutoff large and the winding threshold factor
   $v_1 > 0$ small makes the positive signal linear in $v_1$ while the bounded
   response error scales as $v_1^2$, producing a volume-independent discrete
   probability lower bound $p_{\ast} > 0$ on the conditioned circuit
   ([`Grid.Prepared.fair`](../Winding/GridFair.lean#L65)) for the grid cycle
   fraction $\delta = \mathrm{Grid.fraction}(H, b_0)$ (distinct from the
   $\xi / 3$ threshold of Section 10).
3. **Full 3D window relay and trigonometric continuous-time transfer.** Using
   the 3D precision hierarchy `factor b₀ = 16^(3 * chartCount b₀ + 1)` from
   [`Winding/ScaleChoice.lean`](../Winding/ScaleChoice.lean#L28) to reach every
   translated window in at most $3 J_{\ast}$ steps yields a uniform discrete-mesh
   lower bound
   $\Pr(\exists\thinspace \mathcal{C}:\; \lvert \mathcal{C} \rvert \ge \delta L^3,\; \lvert W_{\mathcal{C}, i} \rvert \ge v_1 \sqrt{L}) \ge p_{\ast}$
   ([`Route.mesh`](../Winding/RouteMesh.lean#L28),
   [`Route.choose`](../Winding/RouteThreshold.lean#L25),
   [`Route.mesh_probability`](../Winding/RouteProbability.lean#L22)).
   Passing to the continuous-time limit $n \to \infty$ at fixed $(L, U, t, \beta)$
   via finite trigonometric averages of $n_{\mathrm{freq}}$ frequencies leaves
   truncation error $I_L / (n_{\mathrm{freq}} v_1 \sqrt{L})^2$ in
   [`signal_lower_often`](../Winding/WaveLimit.lean#L21) (scaled by $\delta$ in
   [`detect_time_often`](../Winding/WaveLimit.lean#L51)), which vanishes as
   $n_{\mathrm{freq}} \to \infty$ using only finiteness of $I_L$. Applying
   [`probability_transfer_often`](../Winding/WaveTransfer.lean#L23) and
   [`Route.physical`](../Winding/RouteTime.lean#L23) preserves the grid size
   threshold $\delta$, sets $b = v_1 \delta p_{\ast} / (4 \pi)$ and
   $p = \delta p_{\ast} / 8$, and establishes
   [`macro_winding`](../Winding/RouteMain.lean#L73).

---

## 12. Exact all-axis neutrality and per-cycle absolute residuals

From Section 8 (`TimedCancellation`), the non-neutral event
$N_0^c = \lbrace \exists j,\; W_j \ne 0 \rbrace$ has measure at most
$3 C e^{-L}$. Raising $L_0(s)$ so that $3 C e^{-L} \le p / 2$ preserves at
least half of the volume-independent probability from Section 11 on the neutral
intersection $E_i = N_0 \cap \lbrace \exists\thinspace \mathcal{C}:\; \lvert \mathcal{C} \rvert \ge \delta L^3,\; \lvert W_{\mathcal{C}, i} \rvert \ge b \sqrt{L} \rbrace$.
On every history in $E_i$, vanishing of $W_i = \sum_{\mathcal{C}} W_{\mathcal{C}, i}$
implies $\sum_{\mathcal{D} \ne \mathcal{C}} W_{\mathcal{D}, i} = -W_{\mathcal{C}, i}$
and hence the existence of an opposite-sign partner cycle
([`witness_same`](../Winding/MacroStrong.lean#L17)).

To control the macroscopic-first-index cancellation error $X_L + Y_L$ without
requiring the second index to be macroscopic, consider the per-cycle absolute
residual

$$
R_{\mathrm{res}, i}
  := \sum_{\mathcal{C}} \left\lvert W_{\mathcal{C}, i}^2
       + \sum_{\mathcal{D} \ne \mathcal{C}} W_{\mathcal{C}, i} W_{\mathcal{D}, i}
     \right\rvert
  = \lvert W_i \rvert \sum_{\mathcal{C}} \lvert W_{\mathcal{C}, i} \rvert.
$$

Pointwise, $R_{\mathrm{res}, i} = 0$ on $N_0$, while off $N_0$ Cauchy–Schwarz
over the at most $L^3$ cycles gives
$R_{\mathrm{res}, i} \le L^3 S_i$. Integrating over $N_0^c$ via Section 8
yields $\mathbb{E}[R_{\mathrm{res}, i}] \le K L^7 e^{-L} \le e^{-L / 2}$ once
$L \ge L_0(s)$ ([`residual_control`](../Winding/MacroRemainder.lean#L40),
[`residual_scale`](../Winding/MacroScalar.lean#L18)). Since
$\lvert X_L + Y_L \rvert \le \mathbb{E}[R_{\mathrm{res}, i}] \le e^{-L / 2}$,
combining this with $a L \le \int_{E_i} S_{\delta, i}\thinspace d\mu \le X_L$
establishes $Y_L / L \le -a / 2$,
$\lvert 1 + Y_L / X_L \rvert \le e^{-L / 2} / (a L)$, and
[`macro_cancellation`](../Winding/MacroStrong.lean#L25).

---

## 13. Prescribed particle subsets, sign reflection, and shared thresholds

Finally, we strengthen the existential cycle witness in $E_i$ to prescribed
finite groups of particle labels and prescribed winding orientations:

**1. Canonical relabeling and spatial reflection invariance.** Relabeling
particles by $\tau \in S_N$ and acting on sites by a site bijection $\psi$
with compatible oriented-edge bijection $\tilde{\psi}$ maps $(x, \sigma)$ to
$(\psi \circ x \circ \tau^{-1}, \tau \sigma \tau^{-1})$ while preserving
legality, on-site interaction energies, and closure. Inductive invariance of
the Duhamel weights transfers via time-forgetting projection to `timedGibbs`
([`law_change`](../Winding/TagMeasure.lean#L20),
[`event_change`](../Winding/TagMeasure.lean#L38)). Choosing the simultaneous
three-axis inversion $x \mapsto L - 1 - x$ reverses every signed hop step
([`inv_step`](../Winding/TagReflection.lean#L58)) while fixing all cycle
lengths and all-axis neutrality, proving exact sign symmetry
$\mu(F_{+}(P)) = \mu(F_{-}(P))$ and hence
$\mu(F_{+}(\varnothing)) = \mu(F_{-}(\varnothing)) \ge p / 2$
([`signed_cover`](../Winding/TagSign.lean#L20),
[`empty_lower`](../Winding/TagSign.lean#L44)). Whenever $P$ is nonempty,
any particle in $P$ belongs to a unique cycle, so $F_{+}(P)$ and $F_{-}(P)$
are disjoint ([`signed_disjoint`](../Winding/TagSign.lean#L30)).

**2. Iterative label inclusion.** On any history in $F_u(P)$ with
$\lvert P \rvert \le \delta V / 2$, the witnessing cycle $\mathcal{C}$
contains at least $\delta V - \lvert P \rvert \ge \delta V / 2$ labels
outside $P$, so

$$
\sum_{j \notin P} \mathbf{1}_{F_u(P \cup \lbrace j \rbrace)}
  \ge \frac{\delta V}{2}\thinspace \mathbf{1}_{F_u(P)}
$$

([`count_tags`](../Winding/TagCount.lean#L25)). By relabeling symmetry
exchanging any two labels outside $P$, all terms on the left have equal
probability, and since there are at most $V$ terms, adding one label retains
at least a factor $\delta / 2$ ([`extend`](../Winding/TagExtend.lean#L30),
[`prescribe`](../Winding/TagExtend.lean#L51)). Induction on
$\lvert P \rvert$ proves [`tagged_winding`](../Winding/TagMain.lean#L30) and,
fixing $k = \lvert P \rvert \ge 1$ after $(R, \delta, b)$,
[`fixed_tags`](../Winding/TagFixed.lean#L26).

**3. Shared thresholds and conditional macroscopic winding.** Taking the common
parameter regime (`max` of $s_0$ and $L_0$, `min` of $R$) and setting
$a = p b^2$ unifies the physical twist curvature, full and macroscopic
cancellation ratios, same-cycle neutral event $E_i$, and prescribed-label
signed probabilities in [`joint_axis`](../Winding/JointAxis.lean#L18) and
[`joint_winding`](../Winding/JointMain.lean#L15). As a direct downstream
corollary verified in [`scripts/Downstream.lean`](../scripts/Downstream.lean),
conditioning `timedGibbs` purely on the event
$G(P) = \lbrace \exists\thinspace \mathcal{C}:\; P \subseteq \mathcal{C},\; \lvert \mathcal{C} \rvert \ge \delta L^3 \rbrace$
gives $\mu(G(P)) \ge 2 p_k > 0$ and
$\mu(F_{+}(P) \mid G(P)) = \mu(F_{-}(P) \mid G(P)) \ge p_k$ without
conditioning on any winding or neutrality property.
