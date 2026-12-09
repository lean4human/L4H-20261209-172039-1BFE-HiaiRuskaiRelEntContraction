# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hiai–Ruskai’s contraction coefficient question for quantum relative entropy and its symmetrization

## Original statement

    Let $\Phi\colon M_d(\mathbb C)\to M_e(\mathbb C)$ be a completely positive trace-preserving map. Let $\mathcal D_d$ be the set of positive definite matrices of trace one in $M_d(\mathbb C)$. Define the standard quantum relative entropy and its symmetrization by
    $$
    H(\rho,\gamma)=\operatorname{Tr}\bigl[\rho(\log\rho-\log\gamma)\bigr],
    \qquad
    S(\rho,\gamma)=H(\rho,\gamma)+H(\gamma,\rho).
    $$
    For $D=H$ or $D=S$, define
    $$
    \eta_D(\Phi)=\sup_{\substack{\rho,\gamma\in\mathcal D_d\\ \rho\ne\gamma}}
    \frac{D(\Phi(\rho),\Phi(\gamma))}{D(\rho,\gamma)}.
    $$
    Does
    $$
    \eta_H(\Phi)=\eta_S(\Phi)
    $$
    hold for every such $\Phi$ in all finite input and output dimensions?

## Source or original work

    Fumio Hiai and Mary Beth Ruskai, Contraction coefficients for noisy quantum channels, arXiv:1508.03551v1 (14 August 2015). §7.1, final paragraph, printed and PDF p. 21. See also §1, final paragraph, p. 4, and Eq. (1), p. 2.

## Definitions and assumptions

    The input and output dimensions $d,e$ are positive integers and may differ. For positive definite inputs, both outputs have the common support $\operatorname{supp}\Phi(I_d)$. Evaluate their logarithms on that support with the natural logarithm. Equivalently, the spectral logarithm can be set to zero on the common kernel before computing the trace. The coefficients are taken to be zero in input dimension $d=1$, where there are no distinct input states.
