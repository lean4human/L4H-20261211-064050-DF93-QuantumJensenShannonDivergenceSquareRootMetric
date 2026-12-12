# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does the square root of quantum Jensen–Shannon divergence define a metric on all mixed states?

## Original statement

    The order-one quantum Jensen–Shannon divergence uses the von Neumann entropy
    
    $$S(A)=-\sum_{i=1}^{n}\lambda_i(A)\ln\lambda_i(A),$$
    
    where the eigenvalues $\lambda_i(A)$ of the density matrix $A$ are counted with multiplicity. Use the natural logarithm and the continuous convention $0\ln 0=0$. For an equally weighted pair of states, set
    
    $$\operatorname{QJD}_1(\rho,\sigma)
      =S\!\left(\frac{\rho+\sigma}{2}\right)-\frac{S(\rho)+S(\sigma)}{2},
      \qquad d(\rho,\sigma)=\sqrt{\operatorname{QJD}_1(\rho,\sigma)}.$$
    
    For every positive integer $n$, does $d$ define a metric on the density matrices on $\mathbb C^n$? That is, do the following hold for all density matrices $\rho,\sigma,\tau$ on that same space?
    
    $$
    \begin{gathered}
    0\le d(\rho,\sigma),\qquad d(\rho,\sigma)=0\ \Longleftrightarrow\ \rho=\sigma,\\
    d(\rho,\sigma)=d(\sigma,\rho),\qquad
    d(\rho,\tau)\le d(\rho,\sigma)+d(\sigma,\tau).
    \end{gathered}
    $$

## Source or original work

    Jop Briët and Peter Harremoës, Properties of Classical and Quantum Jensen-Shannon Divergence, Physical Review A 79, 052311 (2009). Section Six, Conclusions and Open Problems, page twelve, first sentence of the second paragraph.

## Definitions and assumptions

    Let $n\ge 1$ be arbitrary. Each state is an $n\times n$ complex positive semidefinite matrix of trace one. The states may be singular and may fail to commute. All states in a given metric axiom act on the same space.

## Source attribution

Authors: Jop Briët, Peter Harremoës

Location: Section Six, Conclusions and Open Problems, page twelve, first sentence of the second paragraph

Jop Briët and Peter Harremoës posed the metric question. Dániel Virosztek later proved the metric property in all finite dimensions.

Previous manuscript commit: `834e511e2e4902630ce1e0c2b56d1011426a61c1`

## 中文题面

一阶量子 Jensen–Shannon 散度用冯·诺依曼熵定义。

$$S(A)=-\sum_{i=1}^{n}\lambda_i(A)\ln\lambda_i(A),$$

其中 $\lambda_i(A)$ 是密度矩阵 $A$ 的特征值，按重数计入。取自然对数，并按连续延拓约定 $0\ln 0=0$。对两个态的等权混合，定义

$$\operatorname{QJD}_1(\rho,\sigma)
  =S\!\left(\frac{\rho+\sigma}{2}\right)-\frac{S(\rho)+S(\sigma)}{2},
  \qquad d(\rho,\sigma)=\sqrt{\operatorname{QJD}_1(\rho,\sigma)}.$$

对每个正整数 $n$，$d$ 是否为 $\mathbb C^n$ 上密度矩阵集合的度量？也就是说，对同一空间上的任意密度矩阵 $\rho,\sigma,\tau$，下列各式是否都成立？

$$
\begin{gathered}
0\le d(\rho,\sigma),\qquad d(\rho,\sigma)=0\ \Longleftrightarrow\ \rho=\sigma,\\
d(\rho,\sigma)=d(\sigma,\rho),\qquad
d(\rho,\tau)\le d(\rho,\sigma)+d(\sigma,\tau).
\end{gathered}
$$
