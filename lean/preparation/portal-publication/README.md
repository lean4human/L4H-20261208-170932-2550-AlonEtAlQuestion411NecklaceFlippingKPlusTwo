# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Alon–Grabarz–Grytczuk–Więcławska Question 4.11 on fair necklace flipping sequences with at most k+2 cuts

## Original statement

    For every finite open necklace $N$ with $k$ colours, each occurring an even number of times, is there a flipping sequence of fair bisections in which every bisection uses at most $k+2$ cuts? The sequence starts at some fair bisection $(A,B)$ and ends at $(B,A)$. At each step it exchanges two beads of the same colour from opposite shares, and every bead changes shares exactly once in the whole sequence. Equivalently, does every such necklace satisfy $\operatorname{cut}(N)\leq k+2$?

## Source or original work

    Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, Marta Więcławska. Fair splitting of necklaces with valued beads. arXiv:2612.09956v1 (6 December 2026). Question 4.11, first question (§4.6, printed and PDF p. 15). Section 4.1 defines flipping sequences and §4.3 defines the fair cut parameter. Definition 1.1 defines cuts and fairness.

## Definitions and assumptions

    The necklace is a linearly ordered list of beads, with $k$ distinct colours present and $2m$ beads for some nonnegative integer $m$. A fair bisection assigns every bead to one of two shares and gives each share the same number of beads of each colour. A cut is a gap between consecutive beads in different shares. The cut bound includes the first and last bisections. The empty necklace has one empty bisection and zero exchanges and cuts.
