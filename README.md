# Prime predecessors through the ten millionth prime

## Original statement

Let $p_n$ be the $n$th prime with $p_1=2$. For $n\ge2$, let $a(n)$ be the largest prime $q<p_n$ such that $p_n-q=2^i3^j$ for integers $i,j\ge0$. If there is no such prime, put $a(n)=0$.

For every integer $2\le n\le10^7$ we have $a(n)>0$. The bound is on the prime index.

## Source or original work

Lei Zhou reported the initial check. Sean A. Irvine raised the reported bound to ten million in revision twenty-four. Chai Wah Wu later supplied a heap search. Credit for the index change belongs to Irvine.

## Definitions and assumptions

The gap $1$ is permitted. Use the offset $2$ of revision thirty. Position $k$ in the old examples corresponds to the current index $k+1$. In particular $a(2)=2$ and $a(31)=109$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Prime predecessors at a three-smooth distance

https://raw.githubusercontent.com/oeis/oeisdata/1e1949b90910bdfb004d00629912506087e5a27a/seq/A394/A394660.seq

Paper 6b2d8e2aa3bf4a321ae906d6 / 5 / root

SHA-256: 04f74f5fb9a03f8ecce6b95beb82b23e03e56f781d0f47392676aabe72356edc

OEIS A394660, revision thirty, lines five and six, the parenthetical report of verification through the ten millionth index. The offset is on line twenty-nine.

%N A394660 a(n) is the largest prime number such that prime(n)-a(n) is a 3-smooth number where prime(n) denotes the n-th prime number, or zero if no such number exists.
%C A394660 Conjecture: No term is 0 (verified to n=10^7).
