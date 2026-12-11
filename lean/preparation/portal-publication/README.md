# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can tournaments attain every solid-metric dimension in the six proposed ranges?

## Original statement

    Let $\mathcal B=\{(6,4),(7,5),(8,5),(9,5),(10,5),(11,6)\}$. For every $(n,b)\in\mathcal B$ and every integer $k$ with $b\le k\le n$, does there exist a tournament $T$ on exactly $n$ vertices whose solid-metric dimension satisfies $\beta_S(T)=k$?

## Source or original work

    Anni Hakanen and Pavan P D, Solid-Resolving Sets on Directed Graphs, first preprint version, 26 October 2026. Page eight, Section Three, subsection One, the paragraph immediately following Conjecture Three dot Four. The directed-distance convention and Definition One dot One appear on page three. Proposition Three dot Three on page eight gives the upper endpoint.

## Definitions and assumptions

    A tournament is an orientation of a finite complete graph. For vertices $u,v$ in a tournament $T$, let $d_T(u,v)$ be the length of a shortest directed path from $u$ to $v$, with $d_T(u,v)=\infty$ if $v$ is unreachable from $u$. For a nonempty set $X\subseteq V(T)$, set $d_T(u,X)=\min_{x\in X} d_T(u,x)$.
    
    A set $S\subseteq V(T)$ is solid-resolving if for every $v\in V(T)$ and every nonempty $X\subseteq V(T)$ with $X\ne\{v\}$, there exists $w\in S$ such that $d_T(w,v)\ne d_T(w,X)$. The solid-metric dimension $\beta_S(T)$ is the minimum cardinality of a solid-resolving set.
