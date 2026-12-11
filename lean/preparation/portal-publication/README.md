# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s third-order recurrence for the first column of OEIS A235289

## Original statement

    For each positive integer $n$, let $b(n)=T(n,1)$ count the indexed $(n+1)\times 2$ arrays with entries in $\{0,1,2,3\}$ such that every contiguous $2\times 2$ block $\begin{pmatrix} x & y \\ z & w \end{pmatrix}$ satisfies $|x+w-y-z|=4$.
    
    Does the identity
    $$
    b(n)=2b(n-1)+3b(n-2)-6b(n-3)
    $$
    hold for every integer $n\ge 4$?

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, entry A235289, credited 5 January 2014. The Formula section marks the recurrences empirical and lists the third-order identity on its first-column line.

## Definitions and assumptions

    The row index of the sequence begins at $1$. Each filling is counted once with its row and column positions fixed. The diagonal-sum difference and the signed recurrence are evaluated over the integers.
