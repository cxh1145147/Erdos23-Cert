# How to search for a certificate

This note explains how one can find the integer rules. It is outside the proof. The two exact verification procedures need neither these heuristics nor a floating-point environment.

## A finite feasibility problem

Index the nine-vertex representatives by \(j\). Write \(p_j\) for the probability of one specified labelling and \(m_j\) for the number of labelled graphs in its orbit. The probability vector of any actual graph gives
\[
p_j\ge0,\qquad \sum_j m_jp_j=1 .
\]
The paper uses only the part of this information needed for the contradiction. For the numerical search it is convenient to use the coordinates \(m_jp_j\), with sum one.

A seven-vertex base and a binary assignment to its positions and independent masks give a linear form in the \(p_j\). Its coefficient at \(j\) is the sum of the unit-weight cut score over the two-step paths from that base to \(j\). Under the assumption that every cut has cost at least 26, this form must be nonnegative.

The one-vertex score on a fixed seven-vertex base is quadratic in the assigned values. Write \(e_x\) for the coordinate vector of the mask of \(x\). For each path to \(j\) add
\[
18\,\mathrm{sym}\bigl(e_x(e_x+17e_y)^\top\bigr)
\]
to a matrix \(A_{gj}\), where \(\mathrm{sym}(M)=(M+M^\top)/2\). For any vector \(a\), \(a^\top A_{gj}a\) is the contribution at \(j\). Thus \(\sum_j p_j A_{gj}\) must be positive semidefinite. The same construction at a five-vertex base with unit vectors for unordered pair types gives matrices \(B_{gj}\) by adding
\[
380\,\mathrm{sym}\bigl(e_{xy}(2e_{xy}+72e_{yz}+306e_{zt})^\top\bigr).
\]
The overlap terms account for sampling without replacement.

## Looking for a separator

A sufficient certificate is a nonnegative combination of the cut forms and the matrix tests whose coefficient is strictly negative at each \(j\). With \(d_{rj}\) the unit cut coefficients, this amounts to finding nonnegative \(w_r\) and positive semidefinite matrices \(Q_g,R_g\) such that
\[
\sum_r w_r d_{rj}
 +\sum_{|g|=7}\operatorname{tr}(Q_g A_{gj})
 +\sum_{|g|=5}\operatorname{tr}(R_g B_{gj})<0
 \quad\text{for all }j.
\]
Such a separator immediately contradicts feasibility. No theorem of duality or optimality is needed.

The search used candidate cuts from smaller relaxations, explored more colorings during optimization, and used the automorphisms of the base graphs to reduce matrix calculations. It minimized smoothed penalties for violated scalar and matrix tests with a damped Newton iteration. Dual weights and eigenvectors supplied a candidate separator. Symmetry reductions and numerical tolerances were heuristic. The last combination used no degree or edge-count constraints.

## Integer conversion

A rank-one factor \(vv^\top\) contributes the score of the value vector \(v\). Decompose the positive part of each candidate matrix into such factors. Convert the vectors to integers with a common large scale after accounting for the normalization of each score. Scale the linear cut weights quadratically. In the run that produced the supplied certificate the base scale was \(10^{10}\). Small terms were discarded and the surviving entries rounded. Rounding is allowed to change every coefficient. It is accepted only after reevaluating the integer version from the beginning.

The final factors have no floating-point representation in the verifier. They are exactly the integer lists stored in `nine.json`. There are 309 positive cut weights, 217 single-vertex factors and 137 pair factors on 14 five-vertex bases. The number of pair factors in base order is
\[
7,\ 11,\ 13,\ 10,\ 4,\ 15,\ 10,\ 25,\ 4,\ 12,\ 10,\ 9,\ 5,\ 2 .
\]

The independent reverse calculation and the Lean checks begin with the rounded data alone. Reproduction of the numerical optimization trajectory is unnecessary and is not asserted.
