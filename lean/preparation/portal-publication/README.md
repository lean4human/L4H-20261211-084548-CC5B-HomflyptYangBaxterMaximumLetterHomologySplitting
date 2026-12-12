# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Homology splitting by maximum-letter multiplicity for the HOMFLYPT Yang–Baxter operator

## Original statement

    For every alphabet size $m\ge 1$, homological degree $n\ge 0$, and cutoff $\ell\ge 0$, the following isomorphism of $K$-modules exists:
    
    $$
    H_n(C_\bullet^{mf})\cong H_n(C_\bullet^{mf,\ell})\oplus
    H_n(C_\bullet^{mf}/C_\bullet^{mf,\ell}).
    $$

## Source or original work

    Anthony Christiana, Ben Clingenpeel, Huizheng Guo, Jinseok Oh, Józef H. Przytycki, Xiao Wang, and Hongdae Yun. Low Dimensional Homology of the Yang-Baxter Operators Yielding the HOMFLYPT Polynomial. arXiv preprint, 28 February 2025, first version. Conjecture Five dot Nine, Section Five dot Three, page nineteen. The final complex is defined in Definition Three dot Two and Notation Three dot Five.

## Definitions and assumptions

    Set $K=\mathbb{Z}[t]$, with $t=y^2$ in the paper, and let $X^{(m)}=\{v_1<\cdots<v_m\}$ with $m\ge 1$. Let $C_q^m$ be the free $K$-module on all length-$q$ words in this alphabet. The normalized crossing acts on adjacent letters by
    $$
    R(v_a v_b)=
    \begin{cases}
    (1-t)v_a v_b+t\,v_b v_a,&a<b,\\
    v_b v_a,&a\ge b.
    \end{cases}
    $$
    The left face $d_i^\ell$ applies crossings at adjacent pairs from $(i-1,i)$ down to $(1,2)$ and then deletes the first letter in each output word. The right face $d_i^r$ applies crossings from $(i,i+1)$ up to $(q-1,q)$ and then deletes the last letter. An empty crossing list acts as the identity. Extend these maps linearly and use
    $$
    \partial_q=\sum_{i=1}^{q}(-1)^i(d_i^\ell-d_i^r)
    $$
    with zero outgoing differential in degree zero.
    
    The final complex $C_\bullet^{mf}$ is the quotient of $C_\bullet^m$ by the subcomplex spanned by words missing at least one of $v_2,\ldots,v_m$. Thus its basis consists of words containing each of these letters at least once, and $v_1$ is optional. Its induced differential discards output words missing any required letter. For $\ell\ge 0$, let $C_\bullet^{mf,\ell}$ be the subcomplex spanned by the surviving words with at most $\ell$ occurrences of $v_m$. Crossings preserve the multiplicities and the wall maps delete just one letter, so the bound is preserved. The quotient by $C_\bullet^{mf,\ell}$ has the complementary basis with more than $\ell$ occurrences of $v_m$ and the induced quotient differential.

## Source attribution

Authors: Anthony Christiana, Ben Clingenpeel, Huizheng Guo, Jinseok Oh, Józef H. Przytycki, Xiao Wang, Hongdae Yun

Location: Section Five dot Three, Conjecture Five dot Nine, page nineteen of the first arXiv version.

The seven named authors defined the final complex and proposed this homology decomposition. Their table on page twenty reports calculations after specializing the parameter.

Previous manuscript commit: `992d6a88002cadb8524b6abc1d09a2b4a3644aaa`

## 中文题面

对任意字母表大小 $m\ge 1$、同调次数 $n\ge 0$ 及过滤上界 $\ell\ge 0$，存在如下 $K$-模同构：

$$
H_n(C_\bullet^{mf})\cong H_n(C_\bullet^{mf,\ell})\oplus
H_n(C_\bullet^{mf}/C_\bullet^{mf,\ell}).
$$
