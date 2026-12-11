# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Caldwell et al.’s conjecture on super Catalan action graphs

## Original statement

    For nonnegative integers \(m,n\), define the super Catalan numbers by
    \[
    S(m,n)=\frac{(2m)!(2n)!}{m!\,n!\,(m+n)!}.
    \]
    Construct directed, labeled trees \(G_n\) as follows. The graph \(G_0\) has one vertex labeled \(0\) and no edges. To obtain \(G_{n+1}\), retain \(G_n\). For each vertex \(v\) of \(G_n\) and each integer \(0\le\ell\le n\), let \(p_n(v,\ell)\) be the number of directed paths of length \(\ell\) from \(v\) to a vertex labeled \(n\) in \(G_n\). Include the path of length zero from \(v\) to itself when its label is \(n\). Attach
    \[
    \frac{2p_n(v,\ell)}{2^\ell}
    \]
    distinct new vertices labeled \(n+1\), with one directed edge from \(v\) to each new vertex.
    
    Show that both of the following hold.
    
    1. The initial graph has \(S(0,0)=1\) vertex. For every integer \(n\ge 1\), the step from \(G_{n-1}\) to \(G_n\) adds exactly \(S(0,n)\) vertices, each labeled \(n\).
    2. For every integer \(n\ge 0\) and every vertex \(v\) of \(G_n\), take the induced subtree on \(v\) and all its directed descendants, rooted at \(v\). There is an integer \(0\le k\le n\) such that this subtree is isomorphic to \(G_k\) as a rooted directed tree after increasing all labels of \(G_k\) by the same nonnegative integer. The isomorphism preserves the resulting labels.

## Source or original work

    Drew Caldwell and coauthors, Catalan Number Sequences and Generalized Action Graphs. Conjecture Five dot Three, page fifteen of the first arXiv version.

## Definitions and assumptions

    The stage index $n$ ranges over all nonnegative integers. Use the fixed construction in the statement and count paths in the old graph at each step.
