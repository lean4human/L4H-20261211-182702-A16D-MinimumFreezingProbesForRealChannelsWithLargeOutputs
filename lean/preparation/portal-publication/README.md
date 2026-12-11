# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum freezing probes for real channels with large outputs

## Original statement

    Let $d$ and $e$ be the input and output dimensions, with $d\ge 2$ and $e\ge 2d-2$. Fix $0<\alpha<1$ and $0<\beta\le 1$. A probe is a pure input that attains the maximum of the unified conjugate divergence $M^H_{\alpha,\beta}$. Say a real channel freezes a probe if its output still attains that maximum.
    
    A family of probes certifies freezing if every real channel from dimension $d$ to dimension $e$ that freezes all members of the family also freezes every pure maximizer. The least possible size of a certifying family is
    $$
    \left\lceil \frac{1}{2}\left(\frac{d(d+1)}{2}-1\right)\right\rceil .
    $$
    Thus a family of that size can be chosen independently of the channel, and for every smaller family there is a real channel that freezes all its members and fails to freeze some pure maximizer.

## Source or original work

    Trureturing Library note by lexa-ms, Finite calibration by maximally imaginary pure states, subsection Sharp calibration with the two orthogonal output flags. Trureturing formalization request 1986 records the proof. The paper by Tong, Zheng, Wu and Wu supplies the conjugate-divergence framework.

## Definitions and assumptions

    Use finite-dimensional complex state spaces with fixed real bases. A real channel is completely positive and trace preserving and admits real Kraus matrices $K_i\in\mathbb R^{e\times d}$ with $\sum_i K_i^T K_i=I_d$.
    
    For $0<\alpha<1$ and $0<\beta\le 1$, the maximum of $M^H_{\alpha,\beta}$ is $1/((1-\alpha)\beta)$. It is attained exactly when the support of the state is orthogonal to the support of its entrywise conjugate. A normalized pure vector $\psi$ is therefore a probe exactly when $\psi^T\psi=0$. The output attains the maximum exactly when $(K_i\psi)^T(K_j\psi)=0$ for all Kraus indices $i,j$. The Lean target uses these equivalent conditions, including for mixed and singular outputs.
