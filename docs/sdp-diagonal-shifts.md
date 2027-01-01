# Diagonal shifts and adaptive precision for SDP feasibility

Let $A_i=\bar A_i+U_i$ be real symmetric matrices of order $n\ge1$, with
$1\le i\le m$ and $m\ge1$. Write $A(X)_i=\operatorname{tr}(A_iX)$ and
$A^*x=\sum_i x_i A_i$. Fix $b\in\mathbb R^m$ and a symmetric matrix $A_0$.
Use the margins of [Tang and Lim, §2.1 and Appendix F.1](https://arxiv.org/abs/2612.27844):

$$
\begin{aligned}
f_P(A)&=\max_{\|x\|_\infty=1}\min\{\lambda_{\min}(A^*x),-b^\top x\},\\
f_D(A)&=\max_{t\ge0,\ \|(t,x)\|_\infty=1}\lambda_{\min}(tA_0+A^*x).
\end{aligned}
$$

For the primal problem $A(X)=b$, $X\succeq0$, take $f=-f_P$.
For the dual problem $A_0+A^*x\succeq0$, take $f=f_D$.
In both cases $f>0$ certifies feasibility and $f<0$ certifies infeasibility.
At zero either answer is possible. If $b=0$ in the primal problem or
$A_0\succeq0$ in the dual problem, return the zero solution before testing the margin.

## A bound from one diagonal

Fix an integer $W\ge1$. Consider two uniform laws:

- **Full grid:** all upper triangular entries of all $U_i$ are independent
  uniform integers in $\{0,\ldots,W-1\}$. Put $h=n$.
- **Identity shifts:** $U_i=u_i I$, where the $m$ scalars $u_i$ are
  independent uniform integers in the same range. Put $h=1$.

**Theorem 1.** Under either law,

$$
\Pr\{|f|\le\epsilon\}\le \frac{2mh}{W}
$$

for every $\epsilon\ge0$ satisfying the corresponding condition below at every draw:

- Primal: $\epsilon<1/6$ and $3\epsilon L(A)<\|b\|_2^2$, where
  $L(A)=1+\|b\|_\infty+2|\lambda_{\min}(A^*(-b))|$.
- Dual: $\epsilon<1/2$ and there exists $Y\succeq0$ such that
  $\langle A_0,Y\rangle+\epsilon\operatorname{tr}Y+2\epsilon\|A(Y)\|_1<0$.

In particular the bound at $\epsilon=0$ requires only $b\ne0$ or
$A_0\not\succeq0$, respectively. There is no lower bound on $m$ other than $m\ge1$.

*Proof.* Call a draw bad if $|f|\le\epsilon$. At each bad draw we will
choose an index $i$ and a sign $\sigma\in\{-1,1\}$ such that replacing
$A_i$ by $A_i+sI$ for any integer $s$ with $\sigma s\ge1$ gives a draw
that is not bad, whenever the new draw lies in the grid. Write $A'$ for
the new map. Then $(A')^*x=A^*x+s x_i I$.

In the primal case take a maximizer $x$ and choose $x_i=\sigma$ with
$|x_i|=1$. We have $\lambda_{\min}(A^*x)\ge-\epsilon$ and $b^\top x\le\epsilon$.
The shift improves the eigenvalue but need not improve $-b^\top x$.
Correct the latter with $z=-b/L(A')$. By the definition of $L$,

$$
\|z\|_\infty\le1,\qquad b^\top z<-3\epsilon,\qquad
\lambda_{\min}((A')^*z)\ge-1/2.
$$

Thus $-b^\top(x+z)>2\epsilon$, and superadditivity of the smallest
eigenvalue gives

$$
\lambda_{\min}((A')^*(x+z))\ge-\epsilon+1-1/2>2\epsilon.
$$

The vector $x+z$ is nonzero and has maximum norm at most two.
Normalizing it yields $f_P(A')>\epsilon$.

In the dual case take a maximizer $(t,x)$. If $\|x\|_\infty\le2\epsilon<1$,
then $t=1$. Since $A_0+A^*x+\epsilon I\succeq0$, pairing with the given $Y$ yields

$$
0\le\langle A_0,Y\rangle+\epsilon\operatorname{tr}Y+x^\top A(Y)
\le\langle A_0,Y\rangle+\epsilon\operatorname{tr}Y+2\epsilon\|A(Y)\|_1<0.
$$

Hence some $|x_i|>2\epsilon$. Take $\sigma=\operatorname{sign}(x_i)$.
The same $(t,x)$ gives $f_D(A')\ge-\epsilon+s x_i>\epsilon$.
At $\epsilon=0$ a negative direction of $A_0$ supplies a rank-one $Y$.

For identity shifts, fix $i,\sigma$ and the other $m-1$ scalars. At most
one bad draw with this label remains: between two distinct values of $u_i$,
one of the two directed shifts satisfies $\sigma s\ge1$. There are at most
$2m W^{m-1}$ bad draws.

For the full grid, also record an index $j$ where the diagonal of $U_i$
is smallest. Subtract this minimum from that diagonal, leaving all other
entries unchanged. The resulting diagonal lies in the grid and its $j$th
entry is zero. Two bad draws with the same label $(i,\sigma,j)$ and the
same normalized grid would differ only by $sI$ in matrix $i$. The directed
shift property forces $s=0$. With $M$ total draws there are at most $M/W$
normalized grids for each of the $2mn$ labels. Dividing by $M$ proves the bound.
$\square$

**Corollary 2 (linear precision).** Assume $b\ne0$ for the primal problem
or $A_0\not\succeq0$ for the dual problem, respectively. Let the fixed data
be rational with total dense binary length $F$ and let $W=2^\ell$.
Write $N=F+R$, where $R=mn(n+1)\ell/2$ on the full grid and $R=m\ell$
for identity shifts. In either model there is an absolute $C_1$ such that
Theorem 1 applies to $\epsilon=2^{-q}$ for $q=\lceil C_1 N\rceil$.

*Proof.* Every realized entry has magnitude at most $2^{O(N)}$, as do
$L(A)$ and $\sum_i\|A_i\|_{\rm op}$. A nonzero $b$ has a coordinate of
magnitude at least $2^{-F}$. This suffices in the primal case.

In the dual case choose a unit eigenvector $v$ of $A_0$ with negative
eigenvalue $\lambda$ and take $Y=vv^\top$. Then $\operatorname{tr}Y=1$
and $\|A(Y)\|_1\le\sum_i\|A_i\|_{\rm op}$. To see that
$|\lambda|\ge2^{-O(F)}$, expand $\det(zI-A_0)$ and clear denominators
with the product of the denominators of all matrix entries, counting
both triangles. Each product uses any given matrix position at most
once. Each resulting integer term has magnitude at most $2^{O(F)}$;
there are at most $2^n n!$ terms and $n\log n=O(F)$. Remove all factors
of $z$. The remaining constant coefficient has magnitude at least one.
If $|\lambda|<1$, the sum of the absolute values of the nonconstant
terms at $\lambda$ is at most $n2^{O(F)}|\lambda|$, proving the claim.
A sufficiently large $C_1$ now gives the strict dual inequality. $\square$

## A decision procedure that does not know the noise level

Let $B=(2n)^m$. For $p=1,2,4,\ldots$ with $p<B$, obtain a rational estimate
$z_p$ of $f$ with $|z_p-f|\le 2^{-p}/2$. If $|z_p|>2^{-p}/2$, return the
sign of $z_p$. Otherwise double $p$. If the next precision reaches or exceeds
$B$, use the exact decision procedure. Only the realized input is needed.

**Lemma 3.** Suppose a probe at $p$ costs at most $a p^k$ and the exact
procedure costs at most $aB^k$, where $k\ge1$ is an integer. Charge the
loop operations to the probes and the final call. For every integer $q\ge1$ set

$$
S(q)=2a(2q)^k,\qquad D=B^k.
$$

The answer is correct on every draw. The total cost $\tau$ satisfies

$$
\tau\le S(q)D,\qquad \tau>S(q)\ \Longrightarrow\ |f|\le2^{-q}.
$$

*Proof.* A certified sign is correct by the error bound. A failed probe
implies $|f|\le 2^{-p}$. If $|f|>2^{-q}$, no probe at $p\ge q$ can fail.
Thus every failed probe has $p<q$, which also holds if $B\le q$.
Charge an exact call to the first power of two at least $B$ instead of
to $B$ itself. The last charged precision $P$ is either one or twice
the preceding failed precision, so $P\le2q$. Summing the geometric series
of costs gives at most $2aP^k\le S(q)$. This proves the second assertion.
Taking $q=B$ gives the first since
$S(B)\le S(q)D$ for every $q\ge1$. $\square$

The bit bounds used here come from [Tang and Lim, Lemma 3 and Appendices A.1 and F.1](https://arxiv.org/pdf/2612.27844).
Their bounded face optimization takes time polynomial in the realized
length and $p$ for accuracy $2^{-p}/2$. Exact decision costs
$(2n)^{O(m)}$ times a polynomial in the realized length. The latter length
is $O(N)$ on the full grid and $O(F+mn\ell)$ for identity shifts, hence
polynomial in $N$ in both cases. We may therefore take $a$ polynomial in
$N$ and $k$ absolute. The procedure does not use $a,k,N,\ell$ or $q$.
In particular, a short realized encoding does not require a separate
probability estimate.

**Theorem 4 (uniform cost).** Under the assumptions of Corollary 2 and
Lemma 3, set $S=S(q)$ and $\rho=2mh/W$. For every integer $r\ge1$,

$$
\Pr\{\tau>S\}\le\rho,\qquad
\mathbb E[\tau^r]\le(1+\rho D^r)S^r.
$$

In particular $W\ge2mh(2n)^{kmr}$ implies $\mathbb E[\tau^r]\le2S^r$.

*Proof.* Apply Theorem 1 to the implication in Lemma 3. Bound $\tau^r$
by $S^r$ off the slow event and by $S^rD^r$ on it. $\square$

For $n\ge2$, $1\le m<n(n+1)/2$ and $r=1$, identity shifts with
$\ell=\lceil C m\log_2 n\rceil$ thus give polynomial expected cost and
a tail of at most $n^{-\Omega(m)}$ for sufficiently large absolute $C$.
They use $O(m^2\log n)$ random bits. The full grid in the paper uses
$O(mn^2\log n)$ at $\ell=\lceil C'\log_2 n\rceil$. The identity model
uses fewer draws but more bits per draw. It is a different law, not a
proof of the paper's full-grid exponent from Theorem 1 above.

## Higher moments on the original grid

**Theorem 5.** Keep the full grid, rational data, $n\ge2$ and
$1\le m<n(n+1)/2$. Write $\mathbb E_0$ for uniform expectation.
Keep $N=F+mn(n+1)\ell/2$ even when the law changes. The cost $\tau$
counts the decision on the realized input, not the cost of sampling it.
There exist absolute $C,\gamma>0$ and a single polynomial $P$ such that for
any integer $r\ge1$ and $\ell\ge C r\log_2 n$, the following holds.
Set $H=2^{\gamma\ell m}$. Allow any joint law with density $w$ relative
to uniform satisfying

$$
w\ge0,\qquad \mathbb E_0 w=1,\qquad \mathbb E_0 w^2\le H^4.
$$

Then the same procedure gives correct decisions on every draw and

$$
\Pr_w\{\tau>P(N)\}\le H^{-2},\qquad
\mathbb E_w[\tau^r]\le(1+H^{-1})P(N)^r.
$$

*Proof.* The preliminary checks handle $b=0$ in the primal problem and
$A_0\succeq0$ in the dual problem in polynomial time. In the remaining
cases use [Tang and Lim, Proposition 2 and Appendix F.2](https://arxiv.org/pdf/2612.27844),
not the one-diagonal estimate. For absolute $m_0,C_0,\gamma>0$, if
$m\ge m_0$ and $\ell\ge C_0\log_2 n$, their small-value bound at
$q=100n^{160}(N+2)^{100}$ gives
$\Pr_0(E)\le H^{-8}$ for $E=\{|f|\le2^{-q}\}$, after decreasing $\gamma$
if necessary. Take $C\ge\max\{C_0,2k/\gamma\}$. Since $2n\le n^2$,
$D^r=(2n)^{kmr}\le H$. Cauchy–Schwarz gives

$$
\Pr_w(E)=\mathbb E_0[w\mathbf1_E]
\le (\mathbb E_0 w^2\Pr_0(E))^{1/2}\le H^{-2}.
$$

Lemma 3 gives the tail bound at $S(q)$ and
$\mathbb E_w[\tau^r]\le S(q)^r(1+H^{-2}D^r)\le S(q)^r(1+H^{-1})$.
For $m<m_0$, the worst-case factor $D\le(2N)^{km_0}$ is polynomial.
Enlarge $P(N)$ to cover this case, $S(q)$ and the preliminary checks.
It need not depend on $r$ or $w$. $\square$

Uniform sampling is $w=1$. Another example is uniform sampling conditioned
on any event of probability $p\ge H^{-4}$: the density is $1/p$ on the
event and zero elsewhere, so its second moment is $1/p$. This includes
fixing up to $\lfloor4\gamma\ell m\rfloor$ specified bits of the original
grid to arbitrary values. The remaining draws need not be independent
under general conditioning.

## When one matrix has only diagonal noise

**Counterexample 6.** Take $k\ge1$, $n=2k$, $m=k^2+1<n(n+1)/2$ and
$A_0=-I$. Give one constraint matrix independent uniform diagonal entries
and zero off-diagonal entries. Keep the full grid for all other matrices,
independently of the first. For every integer $W\ge1$ there are integer
base matrices such that

$$
\Pr\{f_D=0\}\ge W^{-2k}.
$$

The same lower bound holds for every fixed draw of the other matrices.

*Proof.* Write $A_\star=\operatorname{diag}(z)$, with $z$ uniform in
$\{0,\ldots,W-1\}^{2k}$. For each $1\le i,j\le k$, use one matrix

$$
A_{ij}=2k^2W(E_{i,k+j}+E_{k+j,i})+U_{ij},
$$

where $E_{ab}$ is a matrix unit and $U_{ij}$ is a full symmetric grid draw.
Fix all $U_{ij}$ and suppose $z=0$. Taking $t=0$, $x_\star=1$ and all
$x_{ij}=0$ gives $f_D\ge0$.

If $f_D>0$, there is an $x$ with $X=-I-A^*x\succ0$. Indeed, a positive
definite pencil remains positive definite for some $t>0$; divide by $t$
and reverse the signs of the coefficients. Choose $(i,j)$ maximizing
$|x_{ij}|$ and put $D=k^2W|x_{ij}|$. Each entry of $\sum_{a,b}x_{ab}U_{ab}$
has magnitude at most $D$. Thus every diagonal of $X$ is at most $D-1$,
but $|X_{i,k+j}|\ge 2D-D=D$. Testing $X$ on $e_i\pm e_{k+j}$ gives

$$
2D\le 2|X_{i,k+j}|\le X_{ii}+X_{k+j,k+j}\le 2D-2,
$$

a contradiction. Hence $f_D=0$ whenever $z=0$. This event has probability
$W^{-2k}$ for every fixed draw of the other matrices. Averaging over those
draws preserves the lower bound. $\square$

For any $c>0$, if $k>2/c$ and $W>1$, then $2k<c(k^2+1)$ and the lower
bound exceeds $W^{-cm}$ even at zero tolerance. This rules out a uniform
$W^{-cm}$ estimate conditional on every choice of the first matrix's
off-diagonal entries. It does not contradict the full-grid bound in
[Tang and Lim, (137)](https://arxiv.org/pdf/2612.27844#page=28):
on that grid $A_\star=0$ has probability $W^{-n(n+1)/2}$, not $W^{-n}$.
The [Lean counterexample](../OptimlibTest/SDPPartialGrid.lean) checks both
the fixed-draw and averaged lower bounds, and the strict comparison.

## Prior work and scope

**Diagonal counting (Theorem 1).** [Engel, Mitsis, Pelekis and Reiher, p. 2](https://arxiv.org/pdf/1812.06496#page=2)
partition a finite grid into chains parallel to $(1,\ldots,1)$. Each chain
starts at a point with a zero coordinate. This is the counting step above:
subtracting the minimum finds that starting point. For a fixed label
$(i,\sigma)$, the SDP argument must show that each chain contains at most
one bad draw with that label. It does not require the bad draws to form a
weak antichain. [Stollmann's lemma](https://doi.org/10.1007/s000130050508),
as stated in [Chulaevsky, Theorem 2](https://arxiv.org/pdf/0705.2873#page=5),
uses a related shift but assumes a coordinatewise monotone function with
a uniform increase under diagonal translation. We do not assume this for
either optimized margin.

**Precision and probability (Corollary 2).** On the full grid, the bound
here is $2mn/W$ at $q=O(N)$ bits. [Tang and Lim, Proposition 2](https://arxiv.org/pdf/2612.27844#page=3)
and [Appendix F.2](https://arxiv.org/pdf/2612.27844#page=28) give $W^{-cm}$
at $q=100n^{160}(N+2)^{100}$ under their dimension and grid hypotheses.
Their [§4](https://arxiv.org/pdf/2612.27844#page=5) already counts integer
translations, and [Lemma 14](https://arxiv.org/pdf/2612.27844#page=23)
allows shared parameters chosen after seeing the independent rows.
By contrast, [Rudelson and Vershynin, Corollary 1.4](https://arxiv.org/pdf/1402.4492#page=3)
bounds concentration for a fixed orthogonal projection. It does not justify
choosing the projection from the same random coordinates. Neither the
one-diagonal count nor Theorem 5 establishes $W^{-cm}$ at linear precision.
A [fixed-subspace argument](sdp-subspace-margins.md) gives such an
estimate for draws with an additional restriction on the margin witness.
A [paired count of labels and equations](sdp-paired-count.md) with
[shared parameters](sdp-log-precision.md) and a [record-based choice
of scale](sdp-record-precision.md) gives $W^{-cm}$ for all witnesses
at $O(N\log m)$ bits.

**Adaptive tests and moments (Lemma 3 and Theorem 5).**
[Beier and Vöcking, §4](https://cs.princeton.edu/courses/archive/spring04/cos598B/bib/BeierV.pdf#page=9)
raise precision until they can certify a discrete optimum.
[Bouzidi et al., proof of Proposition 19](https://arxiv.org/pdf/1303.5042#page=19)
double interval precision in root isolation. Here the probes test the SDP
margin, with Tang and Lim's exact test as a fallback.
[Bläser and Manthey, §2.3](https://arxiv.org/pdf/1202.1936#page=5) study
polynomial bounds on all fixed moments of running time. Theorem 5 instead
requires a grid width that depends on the moment order $r$. Its change of
measure is the order-two case of [Atar and Merhav, (9)](https://arxiv.org/pdf/1412.6769#page=4).
