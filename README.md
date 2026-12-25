# Macroscopic Cycle Winding and Exponential Counterflow Cancellation in the Three-Dimensional Bose–Hubbard Mott Insulator

Consider the standard single-component, single-orbital Bose–Hubbard model on the
periodic three-dimensional cubic torus $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^3$
($L \ge 3$, volume $V = L^3$) in the canonical ensemble at unit filling
($N = V$ particles, with no occupation cutoff and no external bath). Counting
each undirected nearest-neighbor bond once, the microscopic Hamiltonian is

$$
H_{\mathrm{phys}}
  = -t \sum_{\langle x, y \rangle} \bigl(b_x^\dagger b_y + b_y^\dagger b_x\bigr)
    + \frac{U}{2} \sum_{x \in \Lambda_L} n_x (n_x - 1),
\qquad U > 0.
$$

In the companion paper
([Hexagon 2612.06688v1](https://hexagonmath.org/2612.06688v1)) and formalization
[`mott-cycles-3d-lean`](https://github.com/takkyu2/mott-cycles-3d-lean)
(Zenodo: [10.5281/zenodo.25577104](https://doi.org/10.5281/zenodo.25577104)),
macroscopic real-particle permutation cycles were proved to coexist with
exponentially decaying one-body correlations $G_L(x, y) = \langle b_x^\dagger b_y \rangle$,
vanishing condensate fraction ($\lVert G_L \rVert / L^3 \to 0$), and
exponentially small equilibrium superfluid stiffness in the strong-coupling
unit-filling regime. That result left open how the total Pollock–Ceperley
winding number $W_i$ decomposes across individual permutation cycles: whether
macroscopic cycles remain topologically unwound in the Mott insulator, or
whether **macroscopic cycles themselves wind at superfluid scale $\Omega(\sqrt{L})$
with volume-independent positive probability while opposite-sign counterflow
cancels the net winding to exponential precision**.

This formalization settles that question unconditionally in the exact canonical
labeled path-integral Gibbs state, constructed directly with real ordered hop
timestamps (`timedGibbs`), as Duhamel pure-hop paths (`pathGibbs`), and as
uniformized waiting-letter words (`gibbs`). For each permutation cycle
$\mathcal{C}$ of the $V$ labeled bosons and each coordinate axis
$i \in \lbrace 1, 2, 3 \rbrace$, let
$W_{\mathcal{C}, i} = L^{-1} \sum_{j \in \mathcal{C}} \Delta_i(j)$
(proved integer-valued on every closed, positive-density history) be the net
signed winding of cycle $\mathcal{C}$ along axis $i$, so that
$W_i = \sum_{\mathcal{C}} W_{\mathcal{C}, i}$. Setting
$S_i := \sum_{\mathcal{C}} W_{\mathcal{C}, i}^2$ and expanding $W_i^2$ splits
the equilibrium superfluid stiffness (helicity modulus) into intra-cycle (self)
and inter-cycle (cross) winding second moments:

$$
I_L := \mathbb{E}\bigl[S_i\bigr]
  = \mathbb{E}\!\left[\sum_{\mathcal{C}} W_{\mathcal{C}, i}^2\right],
\qquad
J_L := \mathbb{E}\!\left[
  \sum_{\mathcal{C}} \sum_{\mathcal{D} \ne \mathcal{C}}
    W_{\mathcal{C}, i} W_{\mathcal{D}, i}
\right],
$$

$$
I_L + J_L = \mathbb{E}\bigl[W_i^2\bigr]
  = \beta F_{i, L}''(0)
  = \beta L\thinspace \Upsilon_{i, L},
\qquad
\Upsilon_{i, L} = \frac{L^2}{L^3} F_{i, L}''(0),
$$

where $F_{i, L}(\varphi) = -\beta^{-1} \log \mathrm{Tr}\thinspace e^{-\beta H_i(\varphi)}$
is the total free energy under a uniform boundary Peierls twist of total angle
$\varphi$ along axis $i$ (phase $\varphi / L$ per forward hop). Let
$P_{2, L} := \mathbb{E}\bigl[\sum_{j = 1}^V (\lvert \mathcal{C}(j) \rvert - 1) / (V (V - 1))\bigr]$
denote the probability that two distinct uniformly sampled particle labels lie
in the same permutation cycle (for $L \ge 2$, where $V (V - 1) > 0$; at $L = 1$,
Lean's `0 / 0 = 0` convention sets `pair = 0`, and all theorems bounding
$P_{2, L}$ require $L \ge 3$).

Write $r = t / U$ for the hopping ratio and $s = 2 \beta t^2 / U$ for the
dimensionless superexchange time, so that $B = \beta U = s / (2 r^2)$. The
unified main theorem [`joint_winding`](Challenge.lean#L833) establishes a
single set of shared thresholds across all observables: there exist universal
constants $C > 0$ and $s_0 \ge 2048$ such that for **every** real $s \ge s_0$,
there exist $R, \delta, b, p > 0$ and an integer $L_0 \ge 3$ (all depending
only on $s$, independent of $r$) such that simultaneously for **all integers**
$L \ge L_0$, **all** physical parameters $U, t, \beta > 0$ with
$2 \beta t^2 / U = s$ and $t / U \le R$, and **all three axes** $i$, on the
continuous-time Gibbs measure $\mu$:

**1. Volume-independent neutral macroscopic winding.** Let $E_i$ be the
measurable event that **all three** total windings vanish identically
($W_1 = W_2 = W_3 = 0$) while a **single** permutation cycle $\mathcal{C}$
simultaneously contains a positive fraction of all particles and winds at
scale $\sqrt{L}$:

$$
E_i = \bigl\lbrace W_1 = W_2 = W_3 = 0,\; \exists\thinspace \mathcal{C}:\;
  \lvert \mathcal{C} \rvert \ge \delta L^3,\;
  \lvert W_{\mathcal{C}, i} \rvert \ge b \sqrt{L} \bigr\rbrace,
\qquad
\mu(E_i) \ge p > 0.
$$

On every history in $E_i$, the winding cycle $\mathcal{C}$ is exactly
compensated by the remaining cycles
($\sum_{\mathcal{D} \ne \mathcal{C}} W_{\mathcal{D}, i} = -W_{\mathcal{C}, i}$),
forcing at least one opposite-sign partner cycle (in Lean, $E_i$ is defined as
`macroOpposed`, intersecting `macroEvent` with `pathOpposed i`, which is
equivalent for all $L \ge 1$ and $b > 0$).

**2. Macroscopic-cycle self-winding and exponential cancellation.** Let
$S_{\delta, i} = \sum_{\lvert \mathcal{C} \rvert \ge \delta L^3} W_{\mathcal{C}, i}^2$
and
$D_{\delta, i} = \sum_{\lvert \mathcal{C} \rvert \ge \delta L^3} \sum_{\mathcal{D} \ne \mathcal{C}} W_{\mathcal{C}, i} W_{\mathcal{D}, i}$
restrict the first cycle index strictly to macroscopic cycles, and set
$X_L = \mathbb{E}[S_{\delta, i}]$, $Y_L = \mathbb{E}[D_{\delta, i}]$, and
$a = p b^2 > 0$. Then:

$$
\begin{aligned}
a L &\le \int_{E_i} S_{\delta, i}\thinspace d\mu \le X_L \le I_L, &
\int_{E_i} D_{\delta, i}\thinspace d\mu &= -\int_{E_i} S_{\delta, i}\thinspace d\mu, \\
0 < I_L + J_L &= \beta L\thinspace \Upsilon_{i, L} \le C e^{-L}, &
0 < 1 + \frac{J_L}{I_L} &\le \frac{C e^{-L}}{a L}, \\
\mathbb{E}\!\left[\sum_{\mathcal{C}} \left\lvert W_{\mathcal{C}, i}^2 +
  \sum_{\mathcal{D} \ne \mathcal{C}} W_{\mathcal{C}, i} W_{\mathcal{D}, i}\right\rvert\right]
  &\le e^{-L / 2}, &
\left\lvert 1 + \frac{Y_L}{X_L} \right\rvert &\le \frac{e^{-L / 2}}{a L},
\end{aligned}
$$

with $J_L / L \le -a / 2$, $Y_L / L \le -a / 2$, and
$\mu(\lbrace \exists j,\; W_j \ne 0 \rbrace) \le 3 C e^{-L}$, together with the
fixed-parameter Mott coexistence package (`Coexist`) at each $(U, t, \beta)$ in
the regime: exponential decay of $\lvert G_L(x, y) \rvert$ and
$\Upsilon_{i, L}$ for all $L \ge 3$, operator norm $\lVert G_L \rVert$ bounded
uniformly in $L$ (so $\lVert G_L \rVert / L^3 \to 0$), and positive
$\liminf_{L \to \infty} P_{2, L}$, with coexistence constants depending on
$(U, s, t / U)$.

**3. Prescribed particle labels, sign symmetry, and conditional winding.** For
any subset $P \subseteq \lbrace 0, \dots, V - 1 \rbrace$ of distinct particle
labels chosen **before** drawing the history with
$\lvert P \rvert \le \delta L^3 / 2$, and either prescribed orientation
$u \in \lbrace +1, -1 \rbrace$, let

$$
F_u(P) = \bigl\lbrace W_1 = W_2 = W_3 = 0,\; \exists\thinspace \mathcal{C}:\;
  P \subseteq \mathcal{C},\;
  \lvert \mathcal{C} \rvert \ge \delta L^3,\;
  u\thinspace W_{\mathcal{C}, i} \ge b \sqrt{L} \bigr\rbrace.
$$

Then both orientations have **identical** probability satisfying

$$
\mu\bigl(F_+(P)\bigr) = \mu\bigl(F_-(P)\bigr)
  \ge \frac{p}{2}\left(\frac{\delta}{2}\right)^{\lvert P \rvert}.
$$

For every fixed positive integer $k = \lvert P \rvert \ge 1$, the events
$F_{+}(P)$ and $F_{-}(P)$ are disjoint, giving volume-uniform positive
probabilities for both signs ([`fixed_tags`](Challenge.lean#L830)).
Consequently, conditioning purely on the labels in $P$ belonging to a common
macroscopic cycle of size at least $\delta L^3$ (without imposing any winding
or neutrality condition in the conditioning event) preserves the same
uniformly positive conditional probability for both signs and exact all-axis
neutrality (verified in [`scripts/Downstream.lean`](scripts/Downstream.lean)).

At any fixed physical couplings $U, t > 0$ with $t / U \le R$ and
$\beta = s U / (2 t^2)$, taking $L \to \infty$ along all integers yields (as an
immediate consequence of the uniform bounds above, and formalized directly as
[`physical_limits`](Challenge.lean#L809) in the extended reals for the extremal
limits without assuming a finite limit for $I_L / L$):

$$
\liminf_{L \to \infty} \frac{I_L}{L} > 0,
\qquad
\limsup_{L \to \infty} \frac{J_L}{L} < 0,
\qquad
I_L + J_L \longrightarrow 0,
\qquad
\frac{J_L}{I_L} \longrightarrow -1.
$$

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Verified theorems

All twenty-five public theorems in [`Solution.lean`](Solution.lean) are listed
in [`comparator.json`](comparator.json) and independently specified in
[`Challenge.lean`](Challenge.lean). [`Challenge.lean`](Challenge.lean) imports
only 35 pinned `Mathlib` submodules (835 lines, 50,414 bytes) and places a
single intentional `by sorry` placeholder at each of the twenty-five theorem
slots. [`Solution.lean`](Solution.lean) proves all twenty-five targets in the
`MottWinding` namespace from [`PublicSpec.lean`](PublicSpec.lean),
[`Mott/`](Mott/), [`BaseSolution.lean`](BaseSolution.lean),
[`Specification.lean`](Specification.lean), and [`Winding/`](Winding/) without
importing `Challenge.lean`, with zero `sorry` placeholders and depending solely
on Lean's three standard axioms (`propext`, `Classical.choice`, and
`Quot.sound`).

In the summary table below, `Coexist` denotes the fixed-parameter Mott
coexistence package (positive $\liminf P_{2, L}$, uniformly bounded
$\lVert G_L \rVert$ with $\lVert G_L \rVert / L^3 \to 0$, and exponential decay
of $\lvert G_L(x, y) \rvert$ and $\Upsilon_{i, L}$ for all $L \ge 3$),
`giantMass` denotes the discrete-history probability $\Pr(G_d)$ of
$G_d = \lbrace \max_{\mathcal{C}} \lvert \mathcal{C} \rvert > d L^3 \rbrace$,
$A_i$ denotes the exact neutral opposite-winding event
($W_1 = W_2 = W_3 = 0$ with two distinct opposite-sign cycles along axis $i$),
$Q_i := \int_{A_i} S_i\thinspace d\mu$ and
$D_i := \int_{A_i} \sum_{\mathcal{C} \ne \mathcal{D}} W_{\mathcal{C}, i} W_{\mathcal{D}, i}\thinspace d\mu$
denote the moments restricted to $A_i$,
$I_{G_d} := \int_{G_d} S_i\thinspace d\mu$,
$J_{G_d} := \int_{G_d} \sum_{\mathcal{C} \ne \mathcal{D}} W_{\mathcal{C}, i} W_{\mathcal{D}, i}\thinspace d\mu$,
$Q_{G, i} := \int_{G_d \cap A_i} S_i\thinspace d\mu$, and
$D_{G, i} := \int_{G_d \cap A_i} \sum_{\mathcal{C} \ne \mathcal{D}} W_{\mathcal{C}, i} W_{\mathcal{D}, i}\thinspace d\mu$
denote their macroscopic-cycle restrictions, and `WQ` / `W3` are the Lean
predicate names for the uniform and fixed-parameter dimensionless formulations.

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`joint_winding`](Challenge.lean#L833) | Unified flagship theorem sharing one set of thresholds $(C, s_0, R, \delta, b, p, L_0)$ across continuous-time twist curvature, $0 < I_L + J_L \le C e^{-L}$, volume-independent neutral macroscopic winding $\mu(E_i) \ge p$, macroscopic self-moment $p b^2 L \le \int_{E_i} S_{\delta, i}\thinspace d\mu \le X_L \le I_L$, exact cancellation on $E_i$, per-cycle absolute residual $\le e^{-L / 2}$, both cancellation ratios $J_L / I_L$ and $Y_L / X_L$, prescribed-label signed probabilities $\mu(F_{\pm}(P)) \ge (p / 2)(\delta / 2)^{\lvert P \rvert}$ for all $\lvert P \rvert \le \delta L^3 / 2$, and `Coexist`. | [Solution](Solution.lean#L310) |
| [`macro_cancellation`](Challenge.lean#L824) | Proves volume-independent positive probability $\mu(E_i) \ge p$ for a single macroscopic cycle ($\lvert \mathcal{C} \rvert \ge \delta L^3$, $\lvert W_{\mathcal{C}, i} \rvert \ge b \sqrt{L}$) under exact all-axis neutrality with partner compensation, together with `Coexist`, $a L \le \int_{E_i} S_{\delta, i}\thinspace d\mu \le X_L$, exact cancellation $\int_{E_i} D_{\delta, i}\thinspace d\mu = -\int_{E_i} S_{\delta, i}\thinspace d\mu$, per-cycle absolute residual $\le e^{-L / 2}$, $\lvert X_L + Y_L \rvert \le e^{-L / 2}$, $Y_L / L \le -a / 2$, and $\lvert 1 + Y_L / X_L \rvert \le e^{-L / 2} / (a L)$. | [Solution](Solution.lean#L300) |
| [`macro_winding`](Challenge.lean#L821) | Proves a volume-independent positive probability $p > 0$ that a single macroscopic cycle satisfies both $\lvert \mathcal{C} \rvert \ge \delta L^3$ and $\lvert W_{\mathcal{C}, i} \rvert \ge b \sqrt{L}$ simultaneously across all $L \ge L_0(s)$, all $0 < t / U \le R(s)$ with $2 \beta t^2 / U = s$, and all axes $i$. | [Solution](Solution.lean#L297) |
| [`tagged_winding`](Challenge.lean#L827) | Proves, together with `Coexist` and $1 \le \delta L^3 / 2$, that for any subset $P$ of distinct particle labels with $\lvert P \rvert \le \delta L^3 / 2$, the signed neutral macroscopic winding events $F_{+}(P)$ and $F_{-}(P)$ are measurable, have equal probability $\ge p (\delta / 2)^{\lvert P \rvert}$, and are disjoint whenever $P$ is nonempty. | [Solution](Solution.lean#L304) |
| [`fixed_tags`](Challenge.lean#L830) | Fixes $R, \delta, b > 0$ before choosing any positive integer $k \ge 1$ and proves, together with `Coexist` and non-vacuity ($\exists P,\; \lvert P \rvert = k$ for every $L \ge L_0$), volume-uniform disjoint signed probabilities $\mu(F_{+}(P)) = \mu(F_{-}(P)) \ge p_k > 0$ and $\mu(F_{+}(P) \cup F_{-}(P)) = 2 \mu(F_{+}(P))$ for every $k$-element label set $P$. | [Solution](Solution.lean#L307) |
| [`macro_moment`](Challenge.lean#L815) | Proves a uniform linear lower bound $a L \le \mathbb{E}[S_{\delta, i}]$ for the squared winding sum restricted strictly to macroscopic cycles of size at least $\delta L^3$ on `timedGibbs`. | [Solution](Solution.lean#L291) |
| [`macro_pair`](Challenge.lean#L818) | Intermediate same-cycle neutral cancellation theorem proving $\mu(E_i) \ge p / L^3$, $a L \le \int_{E_i} S_{\delta, i}\thinspace d\mu$, and exact cancellation $\int_{E_i} D_{\delta, i}\thinspace d\mu = -\int_{E_i} S_{\delta, i}\thinspace d\mu$ together with `Coexist`. | [Solution](Solution.lean#L294) |
| [`timed_law`](Challenge.lean#L761) | Constructs the continuous-time real-timestamp canonical Gibbs measure `timedGibbs` for all $L \ge 1, U > 0, t \ge 0, \beta > 0$, proving measurability, normalization, pushforward to `pathGibbs`, exact positive-density support (`admissible β z ∧ (0 < t ∨ v = [])`), integrability of self, cross, total, and exponential moments, the cycle-character twisted trace identity, and two-sided twist curvature $I_L + J_L = \beta F''(0) = \beta L \Upsilon_{i, L}$. | [Solution](Solution.lean#L235) |
| [`timed_wq`](Challenge.lean#L764) | Proves the continuous-time uniform theorem: with universal $C > 0$ and $s_0 \ge 2048$, for every $s \ge s_0$ simultaneously for all $L \ge L_0(s)$, all physical $(U, t, \beta)$ with $2 \beta t^2 / U = s$ and $t / U \le R(s)$, and all axes $i$, proves $I_L / L \ge a$, $0 < I_L + J_L \le C e^{-L}$, $(I_L + J_L) / L = \beta \Upsilon_{i, L} \le C s e^{-L}$, $J_L / L \le -a / 2$, $0 < 1 + J_L / I_L \le C e^{-L} / (a L)$, uniform convergence $J_L / I_L \to -1$, $\mu(G_d) \ge d$, and `Coexist`. | [Solution](Solution.lean#L238) |
| [`timed_cancellation`](Challenge.lean#L767) | Combines `Coexist`, $P_{2, L} \ge d$, $\mu(G_d) \ge d$, the uniform self, cross, and strict cancellation bounds on `timedGibbs`, and the non-neutral probability bound $\le 3 C e^{-L}$ with the measurable exact neutral opposite-winding event $A_i$: proves $\mu(A_i) \ge b / L^3$, $Q_i \ge a L / 2$, $D_i = -Q_i$, $0 \le I_L - Q_i \le K L^4 e^{-L}$, and $\lvert J_L - D_i \rvert \le (K + C) L^4 e^{-L}$. | [Solution](Solution.lean#L241) |
| [`giant_cancellation`](Challenge.lean#L770) | Restricts both moments on `timedGibbs` to histories containing a macroscopic cycle $G_d$ (simultaneously with `Coexist`, $P_{2, L} \ge d$, and $\mu(G_d) \ge d$): proves $I_{G_d} \ge a L$, $I_{G_d} + J_{G_d} = \int_{G_d} W_i^2\thinspace d\mu$, $0 \le I_{G_d} + J_{G_d} \le C e^{-L}$, $J_{G_d} / L \le -a / 2$, $0 \le 1 + J_{G_d} / I_{G_d} \le C e^{-L} / (a L)$, and on $G_d \cap A_i$ proves $\mu(G_d \cap A_i) \ge b / L^3$, $Q_{G, i} \ge a L / 2$, $D_{G, i} = -Q_{G, i}$, and exponentially small discarded remainders. | [Solution](Solution.lean#L245) |
| [`path_law`](Challenge.lean#L773) | Constructs the pure hop-list Gibbs measure `pathGibbs` (with waiting letters integrated out into Duhamel weights `pathMass`), proving normalization, closing-permutation marginals, Bochner integrability of `pathSelf`, `pathCross`, and `totalTurns^2`, and two-sided free-energy curvature of `magneticFree`. | [Solution](Solution.lean#L249) |
| [`ordered_wq`](Challenge.lean#L776) | Proves uniform per-cycle winding, strict finite-volume positivity, exponential cancellation ratio, macroscopic-cycle probability, and fixed-parameter `Coexist` on `pathGibbs` across all physical realizations of $(U, t, \beta)$ with $2 \beta t^2 / U = s$ and $t / U \le R(s)$. | [Solution](Solution.lean#L252) |
| [`model`](Challenge.lean#L779) | Identifies the physical untwisted Hamiltonian `hamiltonian` and Peierls-twisted Hamiltonian `magnetic` with $U$ times the dimensionless matrices, verifies Hermiticity and positivity/reality of the twisted trace, and proves that the cycle-character sum equals $\mathrm{Tr}\thinspace e^{-\beta H_i(\varphi)} / Z_L$. | [Solution](Solution.lean#L255) |
| [`finite`](Challenge.lean#L782) | Establishes the finite-volume discrete-history identities for all $L \ge 1, U > 0, t \ge 0, \beta > 0$: the simple-graph nearest-neighbor characterization for $L \ge 3$, positive weight for every permutation, exact integer cycle turns, exponential moment summability, absolute cross-pair summability, and the curvature identity $I_L + J_L = \beta L \Upsilon_{i, L}$. | [Solution](Solution.lean#L258) |
| [`wq`](Challenge.lean#L785) | Proves the uniform dimensionless predicate `WQ`: universal existential constants $C, c, s_0 > 0$ chosen before $s$ yield $R(s), a(s) > 0$ such that $I_L / L \ge a$, $0 \le (I_L + J_L) / L \le C s e^{-c L}$, uniform convergence $J_L / I_L \to -1$, and `Coexist` hold simultaneously for all $0 < r \le R(s)$. | [Solution](Solution.lean#L261) |
| [`uniform`](Challenge.lean#L788) | Proves the quantitative uniform theorem with universal $C > 0$, $s_0 \ge 2048$, and an explicit $r$-independent integer threshold $L_0(s) \ge 3$, establishing $P_{2, L} \ge d$, `giantMass` $\ge d$, $I_L \ge a L$, $0 \le I_L + J_L \le C e^{-L}$, $J_L / L \le -a / 2$, $0 \le 1 + J_L / I_L \le C e^{-L} / (a L)$, uniform ratio convergence, and `Coexist`. | [Solution](Solution.lean#L264) |
| [`w3`](Challenge.lean#L791) | Deduces the fixed-parameter dimensionless predicate `W3` from `wq`: at every fixed $s \ge s_0$ and fixed $0 < r \le R(s)$, establishes `Coexist`, eventual bounds on $I_L / L$, $(I_L + J_L) / L$, and $J_L / L \le -a / 2$, and the limit $J_L / I_L \to -1$ as $L \to \infty$. | [Solution](Solution.lean#L267) |
| [`fixed_parameters`](Challenge.lean#L794) | Proves the explicit physical-coupling corollary at fixed $U, t > 0$ ($t / U \le R$) and $\beta = s U / (2 t^2)$, combining `Coexist`, eventual `giantMass` $\ge d$, $I_L + J_L = \beta L \Upsilon_{i, L} \le C e^{-L}$, and $J_L / I_L \to -1$. | [Solution](Solution.lean#L270) |
| [`exact_event`](Challenge.lean#L797) | Proves the discrete-sum formulation of exact neutral counterflow on top of `InVolume`: bounds the non-neutral mass by $3 C e^{-L}$, establishes opposite-winding probability $\ge b / L^3$, restricted self-moment $Q_i \ge a L / 2$, and remainder $0 \le I_L - Q_i \le K L^4 e^{-L}$, and produces explicit positive-density witnesses. | [Solution](Solution.lean#L273) |
| [`integrals`](Challenge.lean#L800) | Expresses the finite-volume discrete-history expectations, twist curvature, exponential moments, and cycle-character identity as Bochner integrals on the discrete probability measure `gibbs` over `Sample L`. | [Solution](Solution.lean#L276) |
| [`uniform_integrals`](Challenge.lean#L803) | Combines uniform ratio convergence, `Coexist`, macroscopic-cycle probability, non-neutral tail, and exact neutral-opposition set integrals at a single radius $R(s)$ on the discrete probability measure `gibbs`. | [Solution](Solution.lean#L279) |
| [`ordered_time`](Challenge.lean#L806) | Proves interval integrability of the physical Duhamel recursion `ordered`, pushforward normalization `HasSum pathMass 1`, exact agreement with `gibbs` fiber probabilities, integer cycle lifts on the support, and preservation of $I_L$ and $J_L$ after erasing waiting letters. | [Solution](Solution.lean#L282) |
| [`physical_limits`](Challenge.lean#L809) | Establishes the extended-real thermodynamic limits at fixed physical $U, t > 0$ and $\beta = s U / (2 t^2)$: $0 < \liminf (I_L / L)$ and $\limsup (J_L / L) < 0$ in `EReal`, together with real limits $I_L + J_L \to 0$ and $J_L / I_L \to -1$. | [Solution](Solution.lean#L285) |
| [`full_support`](Challenge.lean#L812) | Proves that at any $t > 0$, every prescribed initial configuration, permutation, and assignment of integer winding 3-vectors across cycles carries strictly positive probability; consequently $I_L > 0$, $I_L + J_L > 0$, and $\Upsilon_{i, L} > 0$ in every finite volume, and for $L \ge 2$ every initial configuration admits identity-permutation witnesses that are simultaneously neutral-opposed along all three axes as well as zero-winding neutral witnesses. | [Solution](Solution.lean#L288) |

## Reading the specification

The six finite-volume laws (`timed_law`, `path_law`, `model`, `finite`,
`integrals`, `ordered_time`) are stated directly in physical couplings $U > 0$,
$t \ge 0$, and inverse temperature $\beta > 0$; the fourteen physical
thermodynamic and full-support theorems (`joint_winding`, `macro_cancellation`,
`macro_winding`, `tagged_winding`, `fixed_tags`, `macro_moment`, `macro_pair`,
`timed_wq`, `timed_cancellation`, `giant_cancellation`, `ordered_wq`,
`fixed_parameters`, `physical_limits`, `full_support`) take $U, t, \beta > 0$
(with $r = t / U$, $B = \beta U$, and $s = 2 \beta t^2 / U$), while the five
dimensionless theorems (`wq`, `uniform`, `w3`, `exact_event`,
`uniform_integrals`) are parameterized by $0 < r \le R$ and $B = s / (2 r^2)$.
For $L = 1, 2$, the six oriented directions per site are retained as distinct
edge labels; for $L \ge 3$, `Edge L` coincides with the simple nearest-neighbor
graph of the periodic cubic torus
(`separation x y = 1 ↔ ∃! e, src e = x ∧ dst e = y`).

| Component | Meaning |
| --- | --- |
| [Occupation and labeled bases](Challenge.lean#L73) | `Occ (Site L) (L^3)` retains all nonnegative site occupations summing to $N = L^3$ with no local capacity cap. `boson` and `move` define the bosonic hopping matrices on occupation and labeled bases, and `prob` defines the closing-permutation distribution. |
| [Hamiltonians and twist](Challenge.lean#L334) | `hamiltonian L U t` and `magnetic L U t i φ` are the physical untwisted and Peierls-twisted Hamiltonians. `magneticFree` is $-\beta^{-1} \log (\mathrm{Tr}\thinspace e^{-\beta H_i(\varphi)}).\mathrm{re}$ and `helicity` is $(L^2 / L^3) F''(0)$. |
| [Cycle observables](Challenge.lean#L195) | `cycles σ` is the finset of distinct orbits of `σ` (including fixed points). `lift` sums signed microscopic hops of labels in a cycle `C`, `turns` divides by $L$ (proved integer-valued on the support), `withinCycle` sums `turns^2` over cycles, and `betweenCycles` sums ordered distinct pairs. |
| [Discrete, Duhamel, and timed measures](Challenge.lean#L381) | `gibbs` is the probability measure on uniformized words (`Sample L`). `record` erases waiting letters to yield pure hop lists (`Path L`) with Duhamel weights `pathMass` and pushforward measure `pathGibbs`. `timedGibbs` retains all real ordered remaining hop times $\beta > u_1 > \dots > u_n > 0$ via product Lebesgue measure `timedBase` and density `stampDensity`. |
| [Exact neutral opposition and giant cycles](Challenge.lean#L562) | `pathNeutral` requires all three total windings to vanish; `pathOpposed i` additionally requires two distinct cycles with strictly positive and strictly negative windings along axis $i$. `giant d σ` holds when some cycle has more than $d L^3$ particles. |
| [Macroscopic same-cycle winding and residuals](Challenge.lean#L632) | `macroSelf δ i` and `macroCross δ i` restrict the first cycle index to cycles of size at least $\delta L^3$. `macroEvent L δ b i` requires a single cycle satisfying both $\lvert \mathcal{C} \rvert \ge \delta L^3$ and $\lvert W_{\mathcal{C}, i} \rvert \ge b \sqrt{L}$, `macroOpposed` intersects it with `pathOpposed i`, and `pathResidual` sums $\lvert W_{\mathcal{C}, i}^2 + \sum_{\mathcal{D} \ne \mathcal{C}} W_{\mathcal{C}, i} W_{\mathcal{D}, i} \rvert$ over all cycles. |
| [Prescribed labels and shared thresholds](Challenge.lean#L699) | `taggedEvent δ b i P u` requires all-axis neutrality together with a single cycle containing all labels in $P$ of size at least $\delta L^3$ and signed winding $u W_{\mathcal{C}, i} \ge b \sqrt{L}$. `JointAxis` and `JointWinding` unite all bounds under one set of thresholds. |

### Scope and explicit non-claims

To keep the formal claims transparent, we note what is **not** proved here:

1. **Existential thresholds.** The constants $C, c, s_0, R(s), \delta(s), b(s), p(s), a(s), d(s), K(s), L_0(s)$ are existential and not numerically optimized.
2. **No finite upper bound or limit for $I_L / L$.** `physical_limits` proves $0 < \liminf (I_L / L)$ and $\limsup (J_L / L) < 0$ in `EReal` without proving an $O(L)$ upper bound on $I_L$ or existence of $\lim_{L \to \infty} (I_L / L)$. Both exponential cancellation bounds ($0 < 1 + J_L / I_L \le C e^{-L} / (a L)$, giving $J_L / I_L \to -1$, and $\lvert 1 + Y_L / X_L \rvert \le e^{-L / 2} / (a L)$, implying $Y_L / X_L \to -1$) hold unconditionally without assuming a finite limit.
3. **Axis choice and partner length.** In `macro_winding`, `macro_cancellation`, `tagged_winding`, `fixed_tags`, and `joint_winding`, the axis $i$ is selected before the cycle $\mathcal{C}$. No claim is made that $\mathcal{C}$ is the unique longest cycle, that the same cycle winds along all three axes simultaneously, or that the opposite-sign partner cycle is itself macroscopic.
4. **Canonical averaging over initial positions.** In `tagged_winding`, `fixed_tags`, and the downstream conditional theorem, the prescribed labels $P$ are tracked particle indices while initial site positions are integrated over the canonical Gibbs measure rather than fixed to specific lattice sites.
5. **Other observables.** No Poisson–Dirichlet ranked cycle law, zero-temperature spectral gap, positive-temperature compressibility bound, or optical Drude weight is proved in this repository.

## How the proof works

Building on the canonical routing-film and two-hop superexchange library adapted
from [`mott-cycles-3d-lean`](https://github.com/takkyu2/mott-cycles-3d-lean)
(373 modules in [`Mott/`](Mott/) and [`BaseSolution.lean`](BaseSolution.lean),
with localized row-boundary shadow and deletion-budget generalizations in five
`Mott/` modules that leave all upstream theorems unchanged), the 655 original
modules in [`Winding/`](Winding/) proceed in thirteen stages (detailed in
[`docs/Proof.md`](docs/Proof.md)):

1. **Continuous-time real-timestamp Gibbs measure and full support.** Constructs
   `timedGibbs` on the countable union of open time simplices, proves pushforward
   equivalence to Duhamel hop lists (`pathGibbs`) and uniformized words (`gibbs`),
   establishes arbitrary integer cycle-winding support for every $(x, \sigma)$ at
   $t > 0$, and derives the cycle-character twist identity and two-sided
   curvature $I_L + J_L = \beta F''(0) = \beta L \Upsilon_{i, L}$.
2. **Quadratic jet transfer matrices and class-weighted mesh limits.** Tracks
   per-cycle squared displacements across discrete-time routing films using the
   $3 \times 3$ upper-triangular additive representation $T(x)$ and passes to the
   continuous-time limit $n \to \infty$ at fixed $(L, r, B)$, retaining arbitrary
   conjugacy-invariant weights $g(\sigma)$ (in particular the indicator of
   $G_\xi = \lbrace \max_{\mathcal{C}} \lvert \mathcal{C} \rvert > \xi N \rbrace$).
3. **Switch-flipping Dirichlet energy identity.** On the conditioned fair-switch
   circuit, constructs a single-switch voltage field on a wire loop $\mathcal{O}$
   with marked wire $e_0 \in \mathcal{O}$ and solves the forward row Poisson
   equation $(I - M_{\mathrm{cl}}) \phi = \tilde{q}$ for the closed transition
   kernel $M_{\mathrm{cl}}$ to prove that the single-cycle Dirichlet energy
   $\mathcal{E}(\mathcal{O}, e_0)$ averages exactly to the irreducible two-cycle
   partner winding sum.
4. **Local single-cycle dominance without Poisson–Dirichlet assumptions.** Uses
   a positive-semidefinite arc-Gram kernel and finite merge budget to produce a
   single preselected label whose cycle covers at least $1 - \zeta$ of a random
   macrobox with uniform probability $\gamma(s) > 0$, uniform as $r \downarrow 0$
   via row-boundary shadow counting and hybrid labeled-path / two-hop exchange
   insertions.
5. **Sparse-anchor relay around a periodic belt.** Propagates the same marked
   cycle through $48 b_0$ overlapping coordinate charts (where $b_0 = 2^g$ is the
   fixed spatial radix) around the periodic torus without any divisibility
   constraint on $L$, preserving any global history indicator $\mathbf 1_{F}$.
6. **Defective-grid discrete Stokes resistance bound.** Localizes circuit
   dissipation to primal bonds around a hierarchical defect tree, constructs a
   truncated dual height function via shortest-path excision, and applies
   periodic summation by parts across $W_{\mathrm{strip}}$ parallel slices to
   obtain $L \le R_{\ast} \mathcal{E}(\mathcal{O}, e_0)$ and hence
   $I_{G_\xi} = \mathbb E[\mathbf 1_{G_\xi} S_i] \ge a L$.
7. **Temperature-uniform canonical projection and real-tilt $r^2$ recovery.**
   Extends canonical sector comparison to arbitrarily large $B = s / (2 r^2)$ by
   sliding all charge $-1$ clusters of support at most $B$, proves
   $Z_{q_{\mathrm{sec}}} \le D_{\mathrm{proj}} Z_0$ uniformly in $r$, and
   recovers an $(r / r_{\ast})^2$ factor ($r_{\ast} = e^{-131} / 1536$) on
   spanning tilted components to establish
   $0 \le I_L + J_L \le 4 D_{\mathrm{proj}} e^{-L}$ uniformly for all
   $0 < r \le R(s)$.
8. **Real-hop exponential moment and exact neutral opposition.** Bounds the
   real-hop count $H_{\mathrm{hop}}$ via a vacancy-weighted similarity transform
   to prove $\mathbb{E}[(2 e)^{H_{\mathrm{hop}}}] \le \exp((2 + 10000 s) L^3)$,
   converting the non-neutral tail $\le 3 C e^{-L}$ into
   $I_L - Q_i \le K L^4 e^{-L}$, $Q_i \ge a L / 2$, $D_i = -Q_i$, and
   $\mu(A_i) \ge b / L^3$.
9. **Joint macroscopic-cycle cancellation.** Combines the size-selected self
   bound on $G_d$ with pointwise decomposition and complement monotonicity to
   establish $I_{G_d} \ge a L$, $J_{G_d} / L \le -a / 2$,
   $0 \le 1 + J_{G_d} / I_{G_d} \le C e^{-L} / (a L)$, and
   $\mu(G_d \cap A_i) \ge b / L^3$ with $D_{G, i} = -Q_{G, i}$.
10. **Macroscopic-cycle-only self-winding moment.** Filters out short daughters
    inside the finite-circuit switch identity using local road-certificate
    weights and hierarchical defect-path accounting, lifting
    $\mathbb{E}[S_{\delta, i}] \ge a L$ (`macro_moment`) and the inverse-volume
    same-cycle neutral bound (`macro_pair`) to continuous time via a
    size-filtered mesh recorder.
11. **Fourth-moment split resistance and volume-independent same-cycle probability.**
    Proves the switch-flipping fourth-moment bound $\mathbb E_2[Y^4] \le 6 H_T E_T$
    (where $\mathbb E_2[\thinspace \cdot \thinspace]$ is the two-cycle split sum
    normalized by single-cycle weight, $H_T = \mathcal{E}(T, e_0) / 2$ is half
    the parent Dirichlet energy, and $E_T$ weights switches by split resistances),
    pairs it with a bounded dyadic response
    $F_{d_{\mathrm{scale}}}(w) = \sqrt{d_{\mathrm{scale}}}\thinspace w / (d_{\mathrm{scale}} + w^2)$
    across scales $d_{\mathrm{scale}} = L, 2 L, 4 L, \dots$, controls all 3D
    chart windows up to $3 \cdot 48 b_0$ steps in
    [`Winding/ScaleChoice.lean`](Winding/ScaleChoice.lean), and transfers the
    resulting volume-independent positive probability to continuous time via
    finite trigonometric averages (`macro_winding`).
12. **Exact all-axis neutrality and per-cycle absolute residuals.** Intersects
    the volume-independent macroscopic winding event with exact all-axis
    neutrality (discarding mass $\le 3 C e^{-L}$) and bounds the per-cycle
    absolute cancellation residual (`pathResidual`) by $L^3 S_i$ off the
    neutral event to prove that its expectation is at most $e^{-L / 2}$ and
    $\lvert 1 + Y_L / X_L \rvert \le e^{-L / 2} / (a L)$ (`macro_cancellation`).
13. **Prescribed particle subsets, sign reflection, and shared thresholds.**
    Combines canonical label-relabeling invariance, simultaneous three-axis
    spatial reflection $x \mapsto L - 1 - x$, which yields the exact sign symmetry
    $\mu(F_{+}(P)) = \mu(F_{-}(P))$, and iterative particle inclusion,
    which retains a factor $\delta / 2$ per added label while
    $\lvert P \rvert \le \delta L^3 / 2$, to prove `tagged_winding`, `fixed_tags`, the shared-threshold unification
    `joint_winding`, and the downstream conditional-probability theorem in
    [`scripts/Downstream.lean`](scripts/Downstream.lean).

## Repository layout

- [`Challenge.lean`](Challenge.lean) — self-contained Mathlib-only specification of the model and all twenty-five comparison targets (835 lines, 50,414 bytes).
- [`Solution.lean`](Solution.lean) — public proof entry point exposing all twenty-five verified theorems in `MottWinding`.
- [`PublicSpec.lean`](PublicSpec.lean) — standalone public model and specification definitions in `MottWinding` (matching [`Challenge.lean`](Challenge.lean) definition-for-definition without theorem placeholders).
- [`Specification.lean`](Specification.lean) — internal specification predicates in `Mott.Wind.Spec`.
- [`BaseSolution.lean`](BaseSolution.lean) — adapted upstream wrapper exposing the base Bose–Hubbard separation theorems from [`Mott/`](Mott/).
- [`Mott/`](Mott/) — 373 modules providing the canonical occupation basis, routing films, spacetime activity bounds, and base cycle-separation machinery (adapted from [`mott-cycles-3d-lean`](https://github.com/takkyu2/mott-cycles-3d-lean)).
- [`Winding/`](Winding/) — 655 original modules proving per-cycle winding, continuous-time real-timestamp measures, macroscopic same-cycle winding probability, prescribed-label signed bounds, uniform cancellation, and exact neutral opposition.
- [`Axioms.lean`](Axioms.lean) — axiom audit printing `#print axioms` for all twenty-five comparison targets.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) — Palomar Registry configuration, v0.4 metadata, citation metadata, and verbatim Apache-2.0 license.
- [`scripts/`](scripts/) — reproducible single-pass build and audit harness (`verify.sh`, `check.py`, `Interface.lean`, `Downstream.lean`, `finite_checks.py`) and dual-kernel Lake Comparator runner (`compare.sh`).
- [`docs/`](docs/) — mathematical proof guide ([`Proof.md`](docs/Proof.md)), verification report ([`Verification.md`](docs/Verification.md)), finite-volume exact reference output ([`finite-checks.out`](docs/finite-checks.out)), and saved verification logs ([`docs/verification/`](docs/verification/)).

## Verification and reproduction

This repository pins Lean `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) via
[`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), and
[`lake-manifest.json`](lake-manifest.json). On a fresh checkout, fetch the
pinned Mathlib cache once and run the local verification suite and dual-kernel
Lake Comparator check:

```sh
lake exe cache get
VERIFY_JOBS=2 ./scripts/verify.sh
./scripts/compare.sh
```

`scripts/verify.sh` performs a single clean build of `Challenge` and `Solution`
(1,033 modules total: `Challenge` plus `Solution` and its 1,031 imported
modules), verifies all twenty-five targets via `Axioms.lean`, checks
twenty-five independent restatements in a fresh `Restated` namespace, runs
downstream physical-unit and conditional-probability checks
(`scripts/Downstream.lean`) and exact rational finite-volume checks
(`scripts/finite_checks.py`), and runs `scripts/Interface.lean` to verify
body-for-body equality of all 165 model definitions and exact type and axiom
agreement across every local kernel declaration. `scripts/compare.sh` runs
`lake comparator` with both Lean's default kernel and `con-ron --jobs=2 --verified`
using a temporary configuration (keeping [`comparator.json`](comparator.json)
free of `external_kernels`). Full measured timings, resource footprints,
dependency closures, and input fingerprints are recorded in
[`docs/Verification.md`](docs/Verification.md).

## License

Licensed under the Apache License, Version 2.0 ([`LICENSE`](LICENSE)).
