# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Log-concavity of independence polynomials of comaximal graphs of residue class rings

## Original statement

    For each integer $n\ge 2$, let $G_n=\mathcal{G}(\mathbb{Z}/n\mathbb{Z})$, and write its independence polynomial as $I(G_n;x)=\sum_{j\ge 0}a_{n,j}x^j$. Is this polynomial log-concave for every such $n$? Equivalently, does
    $$
    a_{n,j}^{\,2}\ge a_{n,j-1}a_{n,j+1}
    $$
    hold for all $n\ge 2$ and $j\ge 1$, with coefficients above the degree taken to be zero?

## Source or original work

    Elham Mehdi-Nezhad, Domination and maximal intersecting families in comaximal graphs of commutative rings, arXiv version one, 2026. Problem Seven point Three, the coefficient log-concavity question for the independence polynomial in Theorem Five point Five.

## Definitions and assumptions

    The graph $G_n$ has as vertices the nonunits outside the Jacobson radical. Two distinct vertices $u,v$ are adjacent when their principal ideals generate the whole ring. The coefficient $a_{n,j}$ counts the independent vertex sets of size $j$, including the empty set in degree zero.
    
    Write $n=\prod_{i=1}^{k}p_i^{t_i}$ with distinct primes $p_i$ and positive exponents $t_i$. For $k\ge 2$, let $\mathcal P_k$ be the set of nonempty proper subsets of $[k]=\{1,\ldots,k\}$. The type of a residue is the set of indices $i$ for which $p_i$ divides it. A type $A\in\mathcal P_k$ has size
    $$
    w_n(A)=\frac{n}{\prod_{i=1}^{k}p_i}\prod_{i\notin A}(p_i-1).
    $$
    The independence polynomial in Theorem 5.5 is
    $$
    I(G_n;x)=\sum_{\substack{\mathcal F\subseteq\mathcal P_k\\\forall A,B\in\mathcal F,\ A\cap B\ne\varnothing}}
    \ \prod_{A\in\mathcal F}\bigl((1+x)^{w_n(A)}-1\bigr).
    $$
    An intersecting family has pairwise intersecting members. The empty family contributes one. If $k=1$, the graph has no vertices and $I(G_n;x)=1$.
