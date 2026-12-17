# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mitrović’s Conjecture 5.1 on the Euler character of reversing listings

## Original statement

    For a finite poset $P$ and a listing $\omega$, define the Euler character of the family of compatible border sets by
    $$\chi_{\operatorname{Comp}(P,\omega)}=\sum_{T\in\operatorname{Comp}(P,\omega)}(-1)^{|B|-|T|}.$$
    Here $B$ is the set of all internal border positions, so $|B|=n-1$ whenever $P$ has $n\ge 1$ elements.
    
    Conjecture 5.1 asserts that for every finite poset $P$ and every reversing listing $\omega\in\operatorname{Rev}(P)$,
    $$\chi_{\operatorname{Comp}(P,\omega)}\ne 0.$$
    Does this universal assertion hold?

## Source or original work

    Stefan Mitrović, Linear function of a poset, arXiv:2504.20975v1 (2025), Section 5, Conjecture 5.1, p. 23. The Euler character is defined in Section 3 (p. 7), and compatible border sets and reversing listings in Section 3.1 (pp. 8–9).

## Definitions and assumptions

    A listing of an $n$-element poset $P$ is a bijection $\omega$ from the positions $1,\ldots,n$ to its elements. Let $B=\{1,\ldots,n-1\}$ be the set of internal border positions. A subset $T\subseteq B$ cuts the listing into consecutive blocks. Call $T$ compatible if each block, in its listed order, is a linear extension of the subposet induced by its entries. Equivalently, whenever positions $i<j$ lie in the same block, $\omega_j\not\le_P\omega_i$.
    
    Write $\operatorname{Comp}(P,\omega)$ for the family of all compatible border sets, using the paper's identification of compositions with their internal border sets. A member $T$ of this family is inclusion-minimal if no proper subset of $T$ belongs to the family. A listing is reversing, written $\omega\in\operatorname{Rev}(P)$, if every border in $B$ belongs to at least one such minimal member.
    
    For the empty poset, the formalization uses the unique empty listing and the unique empty border set. There are no internal borders when $n\le 1$.
