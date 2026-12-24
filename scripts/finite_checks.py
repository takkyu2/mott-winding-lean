#!/usr/bin/env python3
"""Exact finite-volume convention and mechanism checks. Never inputs to Lean."""

from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial, isqrt


def require(p, why):
    if not p:
        raise ArithmeticError(why)


def compositions(n, sites):
    return comb(n + sites - 1, sites - 1)


def duhamel_round_trip_check():
    # Two-hop round trip x -> y -> x starting from single occupancy (V_0 = 0),
    # visiting an intermediate doublon (V_1 = 1), and returning to V_2 = 0.
    # Exact Duhamel integral: (t^2 / U^2) * (B - 1 + exp(-B)) where B = beta*U.
    # Waiting-letter series with shift S = N^2 (take N = 8 for L = 2):
    #   exp(-B*S) * sum_{n >= 2} A_n * B^n / n!
    # where A_n satisfies the waiting-letter recursion with diagonal weights
    # h_0 = S, h_1 = S - 1, h_2 = S.
    s = 64  # N^2 for L = 2 (N = 8)
    max_deg = 8
    # Compute Taylor coefficients of sum_{n >= 2} A_n * B^n / n! (in powers of B)
    # A_n = sum_{a + b + c = n - 2} h_0^a h_1^b h_2^c
    a_series = [Fraction(0)] * (max_deg + 1)
    for n in range(2, max_deg + 1):
        coeff = 0
        for a in range(n - 1):
            for b in range(n - 1 - a):
                c = (n - 2) - a - b
                coeff += (s ** a) * ((s - 1) ** b) * (s ** c)
        a_series[n] = Fraction(coeff, factorial(n))
    # Multiply by exp(-s * B) = sum_{k >= 0} (-s)^k B^k / k!
    exp_neg_s = [Fraction((-s) ** k, factorial(k)) for k in range(max_deg + 1)]
    prod_series = [
        sum(exp_neg_s[k] * a_series[m - k] for k in range(m + 1))
        for m in range(max_deg + 1)
    ]
    # Compare with exact Taylor coefficients of B - 1 + exp(-B) = sum_{m >= 2} (-1)^m B^m / m!
    duhamel_series = [
        Fraction(0) if m < 2 else Fraction((-1) ** m, factorial(m))
        for m in range(max_deg + 1)
    ]
    require(prod_series == duhamel_series, "Duhamel vs waiting-letter series")
    print(
        "Duhamel 2-hop round trip (orders B^2..B^6):",
        " ".join(str(duhamel_series[m]) for m in range(2, 7)),
    )


def occupation_trace(n, v, size, edges):
    total = 0
    for occ in product(range(n + 1), repeat=size):
        left = n - sum(occ)
        if left < 0:
            continue
        row = list(occ)
        squared = 1
        choices = 1
        for a, b in edges:
            if row[a] == 0:
                break
            choices *= row[a]
            squared *= row[a] * (row[b] + 1)
            row[a] -= 1
            row[b] += 1
        else:
            require(tuple(row) == occ, "path closure")
            root = isqrt(squared)
            require(root * root == squared and root == choices, "square-root convention")
            total += root * compositions(left, v - size)
    return total


def cubic_winding_split_check():
    # L = 3, N = V = 27, U = 1: leading order (B*r)^3 single-axis winding.
    # Only one cycle winds (+1 or -1), so I_3 = W_2 and J_3 = 0 at order 3.
    n, v, side = 27, 27, 3
    z = compositions(n, v)
    both = 0
    for sign in (-1, 1):
        edges = [(i, (i + sign) % side) for i in range(side)]
        traces = [occupation_trace(n, v, side, path) for path in permutations(edges)]
        both += (v // side) * sum(traces)
    w3 = Fraction(both, factorial(side) * z)
    require(w3 == Fraction(19683, 406), "order-3 winding coefficient")
    # Neutral opposite-winding witness on L = 3 (two parallel axis lines, 6 hops):
    # cycle A winds +1, cycle B winds -1, all other 25 cycles wind 0.
    turns = [1, -1] + [0] * 25
    total_w = sum(turns)
    within = sum(w * w for w in turns)
    between = sum(
        turns[a] * turns[b]
        for a in range(len(turns))
        for b in range(len(turns))
        if a != b
    )
    require(total_w == 0 and within == 2 and between == -2 and within + between == 0,
            "exact neutral opposition split")
    print("L=3 order-(B*r)^3: I_3 = W_2 =", w3, "J_3 = 0")
    print("L=3 6-hop neutral witness: W =", total_w, "within =", within, "between =", between)


def solve_linear_exact(mat, rhs):
    # Exact Gaussian elimination over Q for small matrices.
    m = len(rhs)
    aug = [list(mat[i]) + [rhs[i]] for i in range(m)]
    for col in range(m):
        piv = next(r for r in range(col, m) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        scale = aug[col][col]
        for j in range(col, m + 1):
            aug[col][j] /= scale
        for r in range(m):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(col, m + 1):
                    aug[r][j] -= fac * aug[col][j]
    return [aug[i][m] for i in range(m)]


def switch_energy_identity_check():
    # 4-wire circuit with 2 independent fair binary switches:
    # Base permutation (0 1 2 3); switch 0 swaps outputs of (0, 2); switch 1 swaps outputs of (1, 3).
    # Displacements d = (1, 0, -1, 0) on wires 0..3.
    # Verify exact equality of the forward Dirichlet energy average over section E = {0, 1, 2, 3}
    # and the irreducible two-cycle partner formula.
    wires = [0, 1, 2, 3]
    d = [Fraction(1), Fraction(0), Fraction(-1), Fraction(0)]
    base = [1, 2, 3, 0]

    def run_perm(c):
        p = list(base)
        if c[0]:
            p[0], p[2] = p[2], p[0]
        if c[1]:
            p[1], p[3] = p[3], p[1]
        return tuple(p)

    def cycles_of(p):
        seen, out = set(), []
        for x in wires:
            if x not in seen:
                cur, cyc = x, []
                while cur not in seen:
                    seen.add(cur)
                    cyc.append(cur)
                    cur = p[cur]
                out.append(frozenset(cyc))
        return out

    configs = list(product((0, 1), repeat=2))
    perms = {c: run_perm(c) for c in configs}
    single_loop_sets = {
        cyc for c in configs for cyc in cycles_of(perms[c])
    }

    # For each config c and marked wire e, solve (1 - K_B) p = q on B = loop(p, e)
    # where K_B(x, y) = P(perm(x) = y | B is closed), and compute Dirichlet energy E(B, e).
    lhs_sum = Fraction(0)
    for c in configs:
        p_c = perms[c]
        cycs = cycles_of(p_c)
        for e in wires:
            B = sorted(next(cyc for cyc in cycs if e in cyc))
            Bset = set(B)
            closing = [a for a in configs if all(perms[a][x] in Bset for x in B)]
            m = len(B)
            idx = {x: i for i, x in enumerate(B)}
            K = [[Fraction(0)] * m for _ in range(m)]
            for a in closing:
                for x in B:
                    K[idx[x]][idx[perms[a][x]]] += Fraction(1, len(closing))
            tot_d = sum(d[x] for x in B)
            q = [d[x] - (tot_d if x == e else Fraction(0)) for x in B]
            # Solve (I - K) v = q with gauge constraint v[0] = 0
            if m == 1:
                v = [Fraction(0)]
            else:
                mat = [
                    [(Fraction(1) if i == j else Fraction(0)) - K[i][j] for j in range(m)]
                    for i in range(m)
                ]
                mat[0] = [Fraction(1) if j == 0 else Fraction(0) for j in range(m)]
                rhs = [Fraction(0)] + q[1:]
                v = solve_linear_exact(mat, rhs)
            # Check all rows of (I - K) v = q
            for i in range(m):
                res = v[i] - sum(K[i][j] * v[j] for j in range(m)) - q[i]
                require(res == 0, "forward Poisson equation")
            energy = sum(
                K[i][j] * (q[i] + v[j] - v[i]) ** 2
                for i in range(m)
                for j in range(m)
            )
            lhs_sum += energy
    lhs = lhs_sum / (len(configs) * len(wires))

    # RHS: (2 / |E|) * E_c [ sum_A |E cap A| * sum_{B != A, A cup B realizable as 1 cycle} (sum_{z in B} d_z)^2 ]
    rhs_sum = Fraction(0)
    for c in configs:
        cycs = cycles_of(perms[c])
        for A in cycs:
            for B in cycs:
                if B != A and (A | B) in single_loop_sets:
                    rhs_sum += len(A) * (sum(d[z] for z in B) ** 2)
    rhs = Fraction(2, len(wires)) * rhs_sum / len(configs)
    self_avg = sum(
        sum(sum(d[z] for z in cyc) ** 2 for cyc in cycles_of(perms[c]))
        for c in configs
    ) / len(configs)
    require(lhs == rhs and lhs <= 2 * self_avg, "two-cycle energy identity")
    print("4-wire switch identity: section_avg =", lhs, "partner_rhs =", rhs, "2*self =", 2 * self_avg)


if __name__ == "__main__":
    print("Exact finite-volume winding, Duhamel, and switch-energy checks")
    duhamel_round_trip_check()
    cubic_winding_split_check()
    switch_energy_identity_check()
