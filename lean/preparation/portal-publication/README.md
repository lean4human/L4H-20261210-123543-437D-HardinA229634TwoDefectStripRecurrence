# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s recurrence for width-five three-colour arrays with two defects (OEIS A229634)

## Original statement

    Let $a(n)$ count the row-major canonical three-colourings of an $n\times5$ array with exactly two defects, as defined below. Prove that Hardin’s empirical recurrence holds over the integers for every integer $n\ge 21$:
    
    $$
    \begin{aligned}
    a(n) &= 42a(n-1) - 723a(n-2) + 6569a(n-3) - 33687a(n-4) \\
    &\quad + 94839a(n-5) - 116010a(n-6) - 55215a(n-7) + 305043a(n-8) \\
    &\quad - 230994a(n-9) - 118011a(n-10) + 243513a(n-11) - 84933a(n-12) \\
    &\quad - 40719a(n-13) + 42804a(n-14) - 14887a(n-15) + 2598a(n-16) \\
    &\quad - 228a(n-17) + 8a(n-18)
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, OEIS A229634 (entry dated 27 September 2013), sequence name, OFFSET 1,1, and the sole FORMULA line marked “Empirical” for n > 20. Bibkey hardin2013a229634.

## Definitions and assumptions

    For each $n\ge 1$, use the colours $0,1,2$. Scan the cells row by row from top to bottom and left to right in each row. For every cell of colour $c$, each smaller colour must have appeared in an earlier cell. Any initial segment of the available colours is allowed.
    
    The bonds are $(i,j)$ with $(i,j+1)$, $(i,j)$ with $(i+1,j+1)$, and $(i,j+1)$ with $(i+1,j)$ whenever both cells exist. Count each such bond once. A defect is a bond with equal colours at its two cells. The boundary is free and there are no vertical bonds.
