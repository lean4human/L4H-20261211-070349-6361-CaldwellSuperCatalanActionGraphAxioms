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

## Source attribution

Authors: Drew Caldwell, Ali Cochran, Nathan Glisson, Bryce Jennings, Katy McDicken, Luke Proctor, Sarah Klanderman, Amelia Tebbe

Location: Conjecture Five dot Three on page fifteen of the first arXiv version. See Definition One dot Five on page three, Definition One dot Seven on page four, Definitions Five dot One and Five dot Two on page fifteen, and Figure Seven with its discussion on pages fifteen and sixteen.

Caldwell and coauthors posed the two-axiom conjecture. The Trureturing dossier derives the vertex count from its formal proof of Conjecture Five dot Six and gives a paper induction for the shifted subtree isomorphisms.

Previous manuscript commit: `a51112af890841230a0736e474e9dd434e28da12`

## 中文题面

对非负整数 \(m,n\)，定义超卡特兰数
\[
S(m,n)=\frac{(2m)!(2n)!}{m!\,n!\,(m+n)!}.
\]
按下述规则构造有向带标号树 \(G_n\)。\(G_0\) 只有一个标号为 \(0\) 的顶点，没有边。构造 \(G_{n+1}\) 时保留 \(G_n\)。对 \(G_n\) 的每个顶点 \(v\) 及每个整数 \(0\le\ell\le n\)，令 \(p_n(v,\ell)\) 为 \(G_n\) 中从 \(v\) 出发、终点标号为 \(n\) 的长度为 \(\ell\) 的有向路径数。若 \(v\) 的标号为 \(n\)，则计入从 \(v\) 到自身的零长度路径。添上
\[
\frac{2p_n(v,\ell)}{2^\ell}
\]
个互异的新顶点，标号均为 \(n+1\)，并从 \(v\) 向每个新顶点各连一条有向边。

证明以下两项均成立。

1. 初始图有 \(S(0,0)=1\) 个顶点。对每个整数 \(n\ge 1\)，从 \(G_{n-1}\) 到 \(G_n\) 恰好新增 \(S(0,n)\) 个顶点，其标号均为 \(n\)。
2. 对每个整数 \(n\ge 0\) 和 \(G_n\) 的每个顶点 \(v\)，取由 \(v\) 及其所有有向后代诱导出的以 \(v\) 为根的子树。存在整数 \(0\le k\le n\)，将 \(G_k\) 的所有顶点标号统一增加同一个非负整数后，所得的有根有向树与该子树同构，且同构保持平移后的标号。
