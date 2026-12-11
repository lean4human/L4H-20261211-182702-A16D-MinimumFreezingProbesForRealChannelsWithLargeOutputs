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

    The Trureturing team’s Library note Finite calibration by maximally imaginary pure states poses the general calibration question in its opening paragraph. Its subsection Sharp calibration with the two orthogonal output flags proves the sharp count for output dimension at least twice the input dimension minus two. The concluding paragraph of the large-output proof in Trureturing formalization request 1986 gives the same cutoff. Tong, Zheng, Wu and Wu supply the unified conjugate divergence and the real-channel freezing framework.

## Definitions and assumptions

    Use finite-dimensional complex state spaces with fixed real bases. A real channel is completely positive and trace preserving and admits real Kraus matrices $K_i\in\mathbb R^{e\times d}$ with $\sum_i K_i^T K_i=I_d$.
    
    For $0<\alpha<1$ and $0<\beta\le 1$, the maximum of $M^H_{\alpha,\beta}$ is $1/((1-\alpha)\beta)$. It is attained exactly when the support of the state is orthogonal to the support of its entrywise conjugate. A normalized pure vector $\psi$ is therefore a probe exactly when $\psi^T\psi=0$. The output attains the maximum exactly when $(K_i\psi)^T(K_j\psi)=0$ for all Kraus indices $i,j$. The Lean target uses these equivalent conditions, including for mixed and singular outputs.

## Source attribution

Authors: Trureturing team

Location: Trureturing Library note, subsection Sharp calibration with the two orthogonal output flags, from the spanning argument through the last paragraph on the two output flags. Formalization request 1986, large-output proof, from the spanning argument through the concluding paragraph on the exact cutoff.

The general calibration question is stated in the opening Library paragraph. The large-output theorem and both sharp bounds are credited to the Trureturing team as documented in the Library and formalization request 1986. GitHub lists AlyciaBHZ as the issue opener and associates that account with the Library commit. The Git author display name on that commit is lexa-ms. The originator of the general question is undocumented in the available records. Tong, Zheng, Wu and Wu supply the divergence and freezing framework.

Previous manuscript commit: `3198c8411800d8685c998d53802258acff96b223`

## 中文题面

设输入、输出维数分别为 $d$ 和 $e$，满足 $d\ge 2$ 和 $e\ge 2d-2$。固定 $0<\alpha<1$ 和 $0<\beta\le 1$。探针是使统一共轭散度 $M^H_{\alpha,\beta}$ 取到最大值的纯输入态。若实信道的输出仍取到该最大值，就称该信道冻结此探针。

若从维数 $d$ 到维数 $e$ 的每个实信道，只要冻结一个探针族中的所有成员，就必然冻结每个达到最大值的纯态，则称该探针族能够认证冻结。能够认证冻结的探针族最少需要
$$
\left\lceil \frac{1}{2}\left(\frac{d(d+1)}{2}-1\right)\right\rceil
$$
个探针。达到此数目的探针族可以预先选定。对任意更小的探针族，都存在一个实信道冻结其中所有探针，却使某个达到最大值的纯态失去最大值。

## 中文来源说明

Trureturing 团队在资料库笔记《用最大虚性纯态作有限校准》的开篇提出一般校准问题。其中使用两个正交输出标记的精确校准小节证明，当输出维数至少为输入维数的两倍减二时，探针数有精确最小值。Trureturing 形式化请求第 1986 号的大输出证明末段给出同一阈值。Tong、Zheng、Wu 和 Wu 的论文提供统一共轭散度和实信道冻结的研究背景。
