# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Are Lüders order scores monotone under measurement coarse-graining?

## Original statement

    Use the Lüders instruments of $A$ and $B$. For each input $\rho\in\mathcal D_d$, label the outcomes by their measurements in both orders and form the two records
    
    $$
    \begin{aligned}
    p^\rho_{AB}(a,b)&=\operatorname{Tr}\!\bigl(\rho\sqrt{E_a}\,F_b\sqrt{E_a}\bigr),\\
    p^\rho_{BA}(a,b)&=\operatorname{Tr}\!\bigl(\rho\sqrt{F_b}\,E_a\sqrt{F_b}\bigr).
    \end{aligned}
    $$
    
    For probability distributions $p,q$ on the same finite outcome set $X$, use total variation, Jensen–Shannon divergence in bits, and squared Hellinger distance
    
    $$
    \begin{aligned}
    \operatorname{TV}(p,q)&=\frac12\sum_{z\in X}|p(z)-q(z)|,\\
    D_{\mathrm{JS}}(p,q)&=H\!\left(\frac{p+q}{2}\right)-\frac{H(p)+H(q)}2,\qquad
     H(p)=-\sum_{z\in X}p(z)\log_2 p(z),\\
    H^2(p,q)&=1-\sum_{z\in X}\sqrt{p(z)q(z)}.
    \end{aligned}
    $$
    
    Use the convention $0\log_2 0=0$. For each of these three distances $D$, define the optimized order score
    
    $$
    S_D(A,B)=\max_{\rho\in\mathcal D_d}D\!\left(p^\rho_{AB},p^\rho_{BA}\right).
    $$
    
    For every surjection $f:\{1,\ldots,m\}\to\{1,\ldots,k\}$, form the coarse measurement $A^f$ with effects
    
    $$
    E^{f}_c=\sum_{a:\,f(a)=c}E_a .
    $$
    
    Implement each coarse outcome $c$ using the Lüders update $\rho\mapsto\sqrt{E^{f}_c}\,\rho\,\sqrt{E^{f}_c}$. Compute the two coarse order records using these new effects and the original instrument of $B$. The fine and coarse scores are maximized independently over all input states.
    
    Does every such pair of measurements and every such merging of the outcomes satisfy
    
    $$
    S_D(A^f,B)\le S_D(A,B)
    \qquad\text{for all }D\in\{\operatorname{TV},D_{\mathrm{JS}},H^2\}?
    $$

## Source or original work

    Shengjun Wu, Measurement-order dependence bounds uncertainty, contextuality, steering, and Bell nonlocality, first arXiv version from November 2026. See Section Two, subsection B, printed page four, and Section Eight, printed page fifteen.

## Definitions and assumptions

    Let $d,m,n,k$ be positive integers. On $\mathbb C^d$, let $A=(E_a)_{a=1}^{m}$ and $B=(F_b)_{b=1}^{n}$ be positive operator valued measurements. Thus their effects are positive semidefinite and satisfy $\sum_{a=1}^m E_a=I$ and $\sum_{b=1}^n F_b=I$. Let $\mathcal D_d$ be the set of positive semidefinite operators $\rho$ on $\mathbb C^d$ with $\operatorname{Tr}(\rho)=1$. All operator square roots below are the positive semidefinite square roots.
