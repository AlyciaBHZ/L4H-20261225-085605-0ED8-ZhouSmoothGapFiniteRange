# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Prime predecessors through the ten millionth prime

## Original statement

    Let $p_n$ be the $n$th prime with $p_1=2$. For $n\ge2$, let $a(n)$ be the largest prime $q<p_n$ such that $p_n-q=2^i3^j$ for integers $i,j\ge0$. If there is no such prime, put $a(n)=0$.
    
    For every integer $2\le n\le10^7$ we have $a(n)>0$. The bound is on the prime index.

## Source or original work

    Lei Zhou reported the initial check. Sean A. Irvine raised the reported bound to ten million in revision twenty-four. Chai Wah Wu later supplied a heap search. Credit for the index change belongs to Irvine.

## Definitions and assumptions

    The gap $1$ is permitted. Use the offset $2$ of revision thirty. Position $k$ in the old examples corresponds to the current index $k+1$. In particular $a(2)=2$ and $a(31)=109$.
