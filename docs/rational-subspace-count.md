# Counting rational subspaces with a dimension-independent constant

Let $1\le s<p$. A rational $s$-dimensional subspace $E\subset\mathbb R^p$
has a basis of integer vectors. Its height is
$h(E)=\sqrt{\det(Q^\top Q)}$, where the columns of $Q$ form a basis
of $E\cap\mathbb Z^p$ over $\mathbb Z$. Use [`RationalSubspace.height_eq` and `gramDet_eq`](../Optimlib/Analysis/RationalSubspace.lean)
to change the basis. Use [`RationalSubspace.encard_height_eq_choose`](../Optimlib/Analysis/FiniteHeight.lean)
for the exact count $\binom ps$ when $1\le D<\sqrt{2}$.
See the [exact $D=1$ test](../OptimlibTest/MatrixSubspace.lean)
and the [lower bound test](../OptimlibTest/RationalSubspace.lean).

**Proposition.** For all real $D\ge1$,

$$
\#\{E:\dim E=s,\ E\text{ rational},\ h(E)\le D\}
\le C\binom ps D^p
$$

with an absolute constant $C$.

The exponent $p$ is classical. For fixed dimension, see Schmidt's
asymptotic as stated in [Kim, Theorem 1.1](https://arxiv.org/pdf/1908.01245v6#page=1).
[Kim, Theorem 1.3](https://arxiv.org/pdf/1908.01245v6#page=2) and
[its proof in §6](https://arxiv.org/pdf/1908.01245v6#page=21)
give asymptotics for more general heights with dimension-dependent error
constants. We need only an upper bound, but need to control those constants
as $s$ and $p$ grow. For comparison,
[Tang and Lim, (45)](https://arxiv.org/pdf/2612.27844#page=9) count
bases with an $n^{O(sm)}$ factor for $p=m$. In the
[SDP application](sdp-adaptive-subspaces.md) even $p$ may be much
larger than $m$. The general upper bound is not yet formalized.

## A summable error for one row

**Lemma.** Suppose $S$ is a real symmetric $s\times s$ matrix with
$S\succeq I$, $v\in\mathbb R^s$ and $\ell\ge s$ is an integer. For
absolute constants $C_1,c>0$,

$$
\sum_{z\in\mathbb Z^s+v}
(1+z^\top S^{-1}z)^{-\ell/2-1/4}
\le \sqrt{\det S}\,(1+C_1e^{-c\ell}).
$$

*Proof.* For $t>0$ define
$b(t)=1+2\sum_{j\ge1}\exp(-t(j-1/2)^2)$.
Moving the nearest integer to zero shows that
$\sum_{k\in\mathbb Z}\exp(-t(k+w)^2)\le b(t)$ for every real $w$.
Since $(j-1/2)^2\ge j^2/4\ge j/4$, comparison first with a Gaussian
integral and then with a geometric series gives

$$
b(t)\le 1+C_2/\sqrt t \quad(t>0),\qquad
b(t)\le 1+C_2 e^{-t/4}\quad(t\ge1).
$$

Let $g$ be a centered Gaussian vector with covariance $(S-I)/(2t)$,
possibly singular. Diagonalizing $S$ and completing each scalar square
gives

$$
\mathbb E\exp(-t\|z-g\|^2)=(\det S)^{-1/2}\exp(-t z^\top S^{-1}z).
$$

For fixed $g$ the sum on the left factors over coordinates. Thus the
sum of $\exp(-t z^\top S^{-1}z)$ over the shifted grid is at most
$\sqrt{\det S}\,b(t)^s$.

Set $\alpha=\ell/2+1/4$. Integrate this bound against
$t^{\alpha-1}e^{-t}/\Gamma(\alpha)$ on $(0,\infty)$. Nonnegativity
permits the exchange of sum and integral. The gamma integral gives the
left side of the lemma. After dividing by $\sqrt{\det S}$ it remains
to bound the mean of $b(t)^s$.

For $\ell\ge64$ and $t\ge\ell/64$,
$b(t)^s\le\exp(C_2\ell e^{-\ell/256})=1+O(e^{-c\ell})$ for some $c>0$.
On $0<t<\ell/64$ use $b(t)^s\le b(t)^\ell$. The contribution is at most

$$
\frac{(\sqrt{\ell/64}+C_2)^\ell}{\Gamma(\alpha)}
\int_0^{\ell/64}t^{-3/4}\,dt
=\frac{4(\ell/64)^{1/4}(\sqrt{\ell/64}+C_2)^\ell}
        {\Gamma(\ell/2+1/4)} .
$$

By Stirling's formula its $\ell$th root tends to
$\sqrt{2\mathrm e/64}<1$. The same integrability at zero and boundedness
away from zero allow an absolute adjustment for the finitely many
smaller $\ell$. This proves the lemma. $\square$

## Proof of the proposition

Choose $s$ coordinates onto which the projection of $E$ is invertible.
After placing these coordinates first, write $E$ as the graph of a
$(p-s)\times s$ rational matrix $M$. Put

$$
L=\{v\in\mathbb Z^s:Mv\in\mathbb Z^{p-s}\},\qquad q=[\mathbb Z^s:L].
$$

Use [`RationalSubspace.height_graph`](../Optimlib/Analysis/RationalSubspace.lean)
for $h(E)=q\sqrt{\det(I+M^\top M)}$. Use
[`exists_graphDomain_row_cosets`](../Optimlib/Analysis/GraphCosets.lean)
for the $q^{p-s}$ choices of row cosets with integrality domain
containing $L$. The count includes matrices with larger domains.

Fix one coset per row. Let $z_j$ be the transpose of row $j$ of $M$.
Write $a=p-s$ and
$S_i=I+\sum_{j=1}^i z_jz_j^\top$. The [`det_add_vecMulVec` identity](../Optimlib/Analysis/RationalSubspace.lean)
allows us to sum $(\det S_a)^{-(p-1/2)/2}$ over the rows in reverse order.
At step $i$ the exponent of $\det S_i$ is $-(s+i-1/2)/2$.
The lemma with $\ell=s+i-1$ contributes $\sqrt{\det S_{i-1}}$,
so the positive exponent in the denominator drops by $1/2$ for the
next step. Since $S_0=I$ the entire sum is bounded by

$$
\prod_{\ell=s}^{p-1}(1+C_1e^{-c\ell})\le C_3
$$

for an absolute $C_3$. This is why a constant factor per row would
not suffice. Each matrix with integrality domain exactly $L$ and
$h(E)\le D$ contributes at least $(q/D)^{p-1/2}$ in its cosets.
Including the choices of cosets, the count for this $L$ is at most
$C_3 q^{p-s}(D/q)^{p-1/2}$.

Let $a_s(q)$ count the subgroups of index $q$ in $\mathbb Z^s$.
In [Hermite normal form, Chinta, Kaplan and Koplewitz, Proposition 1.3](https://arxiv.org/pdf/1708.08547v2#page=3),
column $j$ with diagonal entry $b_j$ has $b_j^{j-1}$ choices above
the diagonal. Reversing the diagonal indices gives
$a_s(q)=\sum_{q_1\cdots q_s=q}\prod_{i=1}^s q_i^{s-i}$.
Thus

$$
\begin{aligned}
\sum_{q\le D}a_s(q)q^{-s+1/2}
&=\sum_{q_1\cdots q_s\le D}\prod_{i=1}^s q_i^{-i+1/2}\\
&\le 2\sqrt D\prod_{i=2}^s\zeta(i)\le C_4\sqrt D .
\end{aligned}
$$

Here the sum over $q_1$ is at most
$2\sqrt{D/(q_2\cdots q_s)}$, and $\sum_{i\ge2}(\zeta(i)-1)<\infty$.
Multiplying by $C_3D^{p-1/2}$ and allowing all $\binom ps$ choices of
coordinates proves the proposition. $\square$
