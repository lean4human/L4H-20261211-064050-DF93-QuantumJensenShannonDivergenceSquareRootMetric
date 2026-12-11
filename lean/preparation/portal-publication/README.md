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
