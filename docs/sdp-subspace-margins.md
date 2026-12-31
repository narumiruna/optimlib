# Small SDP margins with a witness in a fixed subspace

Use the [margins and full grid](sdp-diagonal-shifts.md) of Tang and Lim.
Let $n\ge2$, $1\le s<m<n(n+1)/2$ and $W\ge2$. Fix a real linear
subspace $E\subset\mathbb R^m$ of dimension $s$ **before** sampling.
Write $f$ for $f_P$ or $f_D$ with its original sign. Define $f_E$ by
restricting $x$ to $E$ in the same maximum:

$$
\begin{aligned}
f_{P,E}&=\max_{x\in E,\ \|x\|_\infty=1}
  \min\{\lambda_{\min}(A^*x),-b^\top x\},\\
f_{D,E}&=\max_{x\in E,\ t\ge0,\ \|(t,x)\|_\infty=1}
  \lambda_{\min}(tA_0+A^*x).
\end{aligned}
$$

**Proposition.** Choose a deterministic $B\ge\max(16,2^n,m)$ such that
$\sum_i\|A_i\|_{\rm op}\le B$ for every draw. In the primal case require
$\|b\|_\infty\ge B^{-1}$; in the dual case require
$\lambda_{\min}(A_0)\le-B^{-1}$. For $\epsilon=B^{-56}$,

$$
\Pr\{-\epsilon\le f_E\le f\le\epsilon\}
\le n^{O(m)} W^{-(m-s)}.
$$

The constant is absolute. There is no assumption on the rank of a
certificate, or on the coefficients of a basis of $E$. For the rational
input of [Tang and Lim, (1)–(2)](https://arxiv.org/pdf/2612.27844#page=2),
assume $b\ne0$ in the primal case or $A_0\not\succeq0$ in the dual case.
Take $B=2^{C N}$ for a sufficiently large absolute $C$, by the
[eigenvalue estimate in Corollary 2](sdp-diagonal-shifts.md#a-bound-from-one-diagonal).
This gives a tolerance of $2^{-O(N)}$.

For example, take the union over all coordinate subspaces of dimension
$s\le(1-\eta)m$ for fixed $0<\eta<1$. There are at most $2^m$ such
subspaces. For $W\ge n^{C_\eta}$ the probability of a small margin **and**
a witness of value at least $-\epsilon$ supported on at most $s$ coordinates
of $x$ is at most $W^{-\eta m/2}$. This does not bound draws that require
a dense witness.

## Proof

### A counting rule for integer entries

Let $p$ independent uniform integers in $\{0,\ldots,W-1\}$ be predicted
to within strictly less than $1/2$ by rational functions of $d$ shared
real parameters, $1\le d\le p$. The parameters may depend on all the
integers. The functions are fixed, with numerators and denominators of
degree at most $D\ge1$, and must be defined at the predicting parameters.

For each prediction $a/b$ compare it with the $W-1$ half-integers
$\ell+1/2$ between consecutive grid points. The strict signs of

$$
b\big(a-(\ell+1/2)b\big),\qquad 0\le\ell<W-1,
$$

identify the predicted integer. By
[Warren, Theorem 3](https://doi.org/10.1090/S0002-9947-1968-0226281-1),
the number of strict sign patterns is at most
$(8\mathrm e Dp(W-1)/d)^d$. Dividing by $W^p$ gives a probability at
most $n^{O(m)}W^{-(p-d)}$ whenever $p=O(m)$ and $D=O(n)$.
We apply this rule after fixing the other grid entries, not after
conditioning on the parameters or on the event being estimated.

### Two witnesses at the same draw

Take a maximizer in $f_E$ and a minimizer from the **unrestricted**
minimax identity for the positive part of $f$. The two witnesses need
not optimize the same problem. Put $t=0$ in the primal case and $u=0$
in the dual case; omit terms involving unused data. Write

$$
M=tA_0+A^*x,\qquad Z_0=M+\epsilon I.
$$

We have $Z_0\succeq0$. The minimax identities and product estimates are
[Tang and Lim, (83)–(84)](https://arxiv.org/pdf/2612.27844#page=16)
and [(139)–(140)](https://arxiv.org/pdf/2612.27844#page=28):

- In the primal case, $b^\top x\le\epsilon$, $\|x\|_\infty=1$ and there
  are $Y\succeq0$, $u\ge0$ with $\operatorname{tr}Y+u=1$ and
  $\|A(Y)-ub\|_1\le\epsilon$.
- In the dual case, $0\le t\le1$, $\|(t,x)\|_\infty=1$ and there is
  $Y\succeq0$ of trace one with
  $\langle A_0,Y\rangle_++\|A(Y)\|_1\le\epsilon$.

In either case $\langle Z_0,Y\rangle\le2\epsilon$: expand the product
using $x^\top(A(Y)-ub)$, $ub^\top x$, $t\langle A_0,Y\rangle$ and
$\epsilon\operatorname{tr}Y$. Only the displayed inequalities are needed.

Write $\mu=\|x\|_\infty$ and $\nu=\operatorname{tr}Y$. In the primal
case, $(1-\nu)\|b\|_\infty\le B\nu+\epsilon$, so $\nu\ge1/(4B^2)$.
In the dual case, if $\mu<1$ then $t=1$, and
$B\mu\ge-\lambda_{\min}(A_0)-\epsilon$, so $\mu\ge1/(2B^2)$.
The other factor is one in each case.

Divide $(t,x)$ by $\mu$ and $(Y,u)$ by $\nu$, retaining their names.
Set $\delta=B^{-48}$ and $Z=tA_0+A^*x+\delta I$. Since
$\epsilon/\mu<\delta$, we now have

$$
\begin{gathered}
x\in E,\quad\|x\|_\infty=\operatorname{tr}Y=1,\quad
Z\succ0,\quad Y\succeq0,\\
\langle Z,Y\rangle\le 2\epsilon/(\mu\nu)+\delta\le2\delta,\qquad
\|A(Y)-ub\|_1\le4B^2\epsilon .
\end{gathered}
$$

Record an index $\star$ with $x_\star=\pm1$ and its sign.
The remaining vector $x$ varies in an affine slice of $E$ of dimension
$s-1$. Use affine coordinates on this slice.

### One pivot threshold

Use largest-diagonal elimination on $Z$. Write $h_j=j(j+1)/2$ and
let $r$ be the least index with $h_r\ge m$. Let $j$ be the number of
pivots at most $1/8$, capped at $r$, and record the last $j$ indices $J$.
With these indices last, partition

$$
Z=\begin{pmatrix}P&Q\\Q^\top&R\end{pmatrix}.
$$

The remaining Schur complement $R-Q^\top P^{-1}Q$ has every entry of
magnitude at most $1/8$. Indeed, the pivots are nonincreasing and the
largest remaining diagonal bounds all entries by positivity. Empty
blocks contribute zero. For $j<r$ all preceding pivots exceed $1/8$,
so [Tang and Lim, Appendix B.4, (97)](https://arxiv.org/pdf/2612.27844#page=19)
gives

$$
\|P^{-1}\|_{\rm op}\le 8 n^2 4^n\le B^5,\qquad
\|P^{-1}Q\|_{\rm op}\le n^2 2^n .
$$

Only the set $J$ is needed: the order of the other indices does not
affect the Schur complement or the graph of $-P^{-1}Q$.

**If $j=r$**, leave unrevealed the $h_r$ upper triangular grid entries
of $A_\star[J,J]$ and fix all others. The blocks $P,Q$ now depend only
on the affine coordinates of $x$ and, in the dual case, on $t$. Replacing
$R$ by $Q^\top P^{-1}Q$ predicts the unrevealed integers to within $1/8$:
subtract all known contributions, including the base matrix, and divide
by $x_\star=\pm1$. The predictors are rational of degree $O(n)$ by
the adjugate formula. Here $p=h_r\le 3m$ and at most $s$ parameters
are needed, so $p-d\ge m-s$ (pad with an unused parameter if necessary).

**If $j<r$**, put $T=\begin{pmatrix}-P^{-1}Q\\I_j\end{pmatrix}$. Factor $Y=VV^\top$ and
write $V_J$ for the rows in $J$. Completing the square in
$\operatorname{tr}(V^\top ZV)$ and dropping the nonnegative Schur term gives

$$
\|V-TV_J\|_F^2\le\|P^{-1}\|_{\rm op}\langle Z,Y\rangle
\le 2B^{-43}\le B^{-42}.
$$

As $\|V\|_F=1$, necessarily $j>0$ and $\|TV_J\|_F\ge1/2$.
Also $\|T\|_{\rm op}\le B^4$. Thus we can record an index $a\in J$
with $y=Y_{aa}\ge1/(4j B^8)\ge B^{-10}$. Put

$$
Y'=T Y[J,J] T^\top,\qquad H=Y[J,J]/y,\qquad G=T H T^\top.
$$

Then $G_{aa}=H_{aa}=1$ (using the indices in $J$).
The difference of the two Gram matrices satisfies

$$
\|Y-Y'\|_*
\le(\|V\|_F+\|TV_J\|_F)\|V-TV_J\|_F\le3B^{-21},
$$

where $\|\cdot\|_*$ is the nuclear norm. It follows that

$$
\big|\langle A_i,G\rangle-(u/y)b_i\big|
\le(4B^2\epsilon+3B^{-20})/y < 1/(8m).
$$

Leave unrevealed exactly these independent integers:

1. All $h_j$ upper triangular grid entries of $A_\star[J,J]$.
2. The grid entry at $(a,a)$ of each $A_i$ with $i\ne\star$.

They all lie in the trailing block, so $P,Q$ still use only fixed
entries and the pencil parameters. For $i\ne\star$, put
$C_i=A_i-(U_i)_{aa}E_{aa}$, a known matrix. Predict $(U_i)_{aa}$ by

$$
(u/y)b_i-\langle C_i,G\rangle .
$$

The error is less than $1/(8m)$ because $G_{aa}=1$. Substitute the
**real predictions**, without rounding, in the Schur calculation for
$A_\star[J,J]$. The error of each resulting prediction is at most
$1/8+(m-1)/(8m)<1/2$ since $|x_i|\le1$.

The $p=h_j+m-1$ integers are therefore predicted jointly by rational
functions of the following parameters:

- $s-1$ affine coordinates of $x$;
- $h_j-1$ entries of $H$, using $H_{aa}=1$;
- one scalar, $t$ in the dual case or $u/y$ in the primal case.

All denominators divide $(\det P)^2$ in these formulas, and the degrees
are $O(n)$. The count is $d=s+h_j-1$, hence $p-d=m-s$ independently
of $j$. This cancellation is why no intermediate rank is excluded.

For each possible record, apply the counting rule to its specified
entries and average over the fixed entries. The number of records is
at most $2m(n+1)\sum_{j=0}^r\binom nj=n^{O(m)}$. The union bound permits
the record and all witness parameters to depend on the full draw.
This proves the proposition. $\square$

## Scope and prior work

This is a written argument, not a Lean theorem. The grid is unchanged,
unlike the [partial-grid counterexample](sdp-diagonal-shifts.md#when-one-matrix-has-only-diagonal-noise).

[Tang and Lim, §§5.1–5.3](https://arxiv.org/pdf/2612.27844#page=9)
and their [Lean proof of the vector case](https://github.com/TTYmath/SDPFeasibility_Lean/blob/0c41fec78ee01ededc0bfe4387f330e11d06c3a5/Section5.md)
also use a Schur block and complementary row equations. They count
candidate rational subspaces, split the randomness, and test at several
precisions. Here a single set of entries is predicted jointly on the
original grid. The subspace is fixed in advance, so the result does not
pay for selecting an arbitrary subspace from the draw.

[Nie, Ranestad and Sturmfels, Theorem 7](https://arxiv.org/pdf/math/0611562#page=11)
count dimensions for exact complementarity with generic data, not
probabilities of approximate contact on a discrete grid.
[Ding et al., Lemma 4.3](https://tropp.caltech.edu/papers/DYCTU21-Optimal-Storage-Approach.pdf#page=11)
bound the error of compression to a spectral subspace using the trace
product. Here the graph of $-P^{-1}Q$ also makes the approximation
rational in the pencil parameters.
[Cifuentes and Moitra, Theorem 5](https://arxiv.org/pdf/1912.01745#page=6)
bound the probability of spurious approximate critical points under
continuous cost perturbations. Their volume bound does not apply to
independent integer perturbations of the constraint matrices.

In particular, taking $E=\mathbb R^m$ would give no saving. A union
bound over a predetermined family of $L$ subspaces costs a factor $L$.
The [data-dependent bound](sdp-adaptive-subspaces.md) controls the cost
of selecting a rational subspace of low height. Subspaces of intermediate
height can still consume the entire $W^{m-s}$ saving. The
full-grid bounds of [Tang and Lim, Proposition 2](https://arxiv.org/pdf/2612.27844#page=3)
and [(137)](https://arxiv.org/pdf/2612.27844#page=28) do not require the
restricted witness. They use $100n^{160}(N+2)^{100}$ bits as a sufficient
precision.
