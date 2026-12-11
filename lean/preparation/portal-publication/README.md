# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Liu’s square-root lower-bound question for the CTLN stability threshold

## Original statement

    For each network size $n$, let $q^*(n)$ be the supremum of the inhibition ratios $q>1$ realized by nondegenerate, non-clique combinatorial threshold-linear networks on exactly $n$ vertices that have a linearly stable full-support fixed point. Set $q^*(n)=1$ if no such ratio exists. The conditions for realizing a ratio are given below.
    
    Is $q^*(n)=\Omega(\sqrt n)$? That is, do there exist a real constant $c>0$ and a natural number $n_0$ such that
    $$
    q^*(n)\ge c\sqrt n \qquad \text{for every integer }n\ge n_0?
    $$

## Source or original work

    Weida Liu, Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks, version two, posted December 2, 2026. Section Five, page eleven, opening paragraph, final sentence. The definitions are on pages two and three.

## Definitions and assumptions

    Use a loopless directed graph on $n$ vertices. Its non-edge matrix $N$ has zero diagonal. For distinct vertices $i,j$, the entry $N_{ij}$ is one if the arc from $j$ to $i$ is missing and zero otherwise. Require at least one missing arc.
    
    The legal parameters satisfy $\varepsilon>0$, $\delta>0$, and $\varepsilon<\delta/(1+\delta)$. The realized ratio is exactly $q=\delta(1-\varepsilon)/\varepsilon$. With the uniform input scaled to one, put
    $$
    A=I-W=\varepsilon I+(1-\varepsilon)J+(\delta+\varepsilon)N,
    $$
    where $I$ is the identity and $J$ is the all-ones matrix. A linearly stable full-support fixed point requires a real vector $x$ with every coordinate strictly positive, $Ax=\mathbf{1}$, and strictly positive real parts for every complex eigenvalue of $A$.
    
    For global nondegeneracy, require $\det A_{\rho,\rho}\ne0$ for every nonempty vertex set $\rho$. For each such $\rho$ and each column of $A_{\rho,\rho}$, also require a nonzero determinant after replacing that column by the all-ones vector.
