# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Anderson–Weippert conjecture on prime-power target order for controlled qudit gates

## Original statement

    Let $p$ be a prime and $n\ge 0$ an integer. Let $U$ be a unitary on $n$ qudits of local dimension $p$. Form $C(U)$ on one control qudit and these $n$ target qudits by applying $U$ in the control block labeled $1$ and the identity in every other block. If $C(U)$ belongs to some finite level of the Clifford hierarchy, must the exact multiplicative order of $U$, including its global phase, equal $p^m$ for some integer $m\ge 0$?
    
    The $p$ blocks of size $p\times p$ described in §4 correspond to $n=1$. The formulation here uses the same control rule for all $n\ge 0$.

## Source or original work

    Jonas T. Anderson and Matthew Weippert, Controlled Gates in the Clifford Hierarchy, arXiv:2410.04711v3 (2025). DOI 10.48550/arXiv.2410.04711. §4, “Extensions to Qudits,” printed p. 7, opening paragraph, sentences beginning “It is tempting to conjecture for the qudit case” and ending “We leave this as an open problem.”

## Definitions and assumptions

    Index the computational basis of each qudit by $\mathbb Z/p\mathbb Z$, with the control in coordinate $0$. Use the shift $X\lvert j\rangle=\lvert j+1\rangle$ and clock $Z\lvert j\rangle=e^{2\pi i j/p}\lvert j\rangle$. On $r$ qudits, the Pauli set $\mathcal P_r$ consists of the operators
    $$
    c\bigotimes_{t=1}^{r}\bigl(X^{a_t}Z^{b_t}\bigr),
    \qquad |c|=1,\quad a_t,b_t\in\mathbb Z/p\mathbb Z.
    $$
    For each $r$, define $\mathrm{CH}^{(r)}_0=\varnothing$, $\mathrm{CH}^{(r)}_1=\mathcal P_r$, and for $k\ge 1$ set
    $$
    \mathrm{CH}^{(r)}_{k+1}
    =\{V\ \text{unitary}\mid VPV^\dagger\in\mathrm{CH}^{(r)}_k\text{ for every }P\in\mathcal P_r\}.
    $$
    The membership hypothesis uses $r=n+1$. The exact order is the least positive $s$ such that $U^s=I$ when such an $s$ exists.
