# A lower bound from pruning honeycomb boundary states

For fixed polyiamonds, counted up to translation alone, the proposed interval is
$$
\boxed{\frac{149611}{50000}\ \leq\ \lambda_T\ \leq\ 3.6108}.
$$
The lower bound **2.99222** increases the 2.99031 in [#294357](https://github.com/lefttosolve2/open-math-agents/pull/294357) by 0.00191. For the other end I use [Barequet, Rote and Shalah (2019)](https://barequet.cs.technion.ac.il/papers/gcpu-ec19.pdf), as allowed by the one-sided contract. See also [#276973](https://github.com/lefttosolve2/open-math-agents/pull/276973) for a stronger proposed upper bound. The exact constant remains open.

Run `python -I run.py` with Python 3.12 and NumPy. It constructs the graph and weights from scratch, audits all transitions and checks integer inequalities. Its last line gives the interval as exact strings. Times, array digests and other diagnostics go to standard error.

## Which states to keep

A state describes the occupied sites and connections that can affect the next step. A missing state can sometimes be replaced by forgetting information. This costs walks if later choices require the forgotten information. A larger starting catalogue can reduce that loss.

I use a width of 18 as in #294357, raising the score cutoff from 181 to 188. Simply enlarging all of its arrays would exceed the memory budget. The new step is to prune by **incoming** exact transitions before choosing any replacements. Keep the start and sink. For eight rounds keep other states only if they have a predecessor in the preceding round. This preserves every path from the start in the exact graph. It can discard a state that would have become useful after adding replacements, so the final result needs a fresh verification.

| Stage | States including the sink |
| --- | ---: |
| Initial catalogue with singleton masks | 46,763,047 |
| Union with direct successors | 82,539,496 |
| After predecessor pruning | 69,919,566 |

The last row leaves 14,667,939 more live states than the earlier test. The particular scores, search and pruning choices have no mathematical authority. The two tests that matter are that each nonzero transition is legal and that the resulting graph satisfies a growth inequality.

## From decisions to fixed polyiamonds

Write $A_{i,j}$ and $B_{i,j}$ for the two orientations. Choose coordinates in which $A_{i,j}$ has neighbours $B_{i,j}, B_{i-1,j}, B_{i,j-1}$. The map $t=i+Wj$ for $W=18$ identifies points differing by multiples of $(W,-1)$. In this quotient $A_t$ is adjacent to $B_t,B_{t-1},B_{t-W}$.

A finite connected quotient set with minimum occupied index zero lifts to a fixed polyiamond of the same size. Choose a spanning tree deterministically and a lift of its root. Each tree edge has a unique direction to lift from its parent. Different vertices have distinct lifts since their projections differ. The tree ensures connectivity even when an additional edge fails to lift. Any translation between the resulting planar animals preserves orientation and adds one common integer to all projected indices. Normalizing the minimum index makes that integer zero. Thus the quotient set is recoverable up to the desired equivalence.

Start with $B_0$ alone. At each $t=1,2,\ldots$ choose one code $c=2a+b$ specifying occupancy of $A_t,B_t$ respectively. Before that decision, record some occupied B sites in slots $t-W$ through $t-1$. Record them as blocks. Each block certifies mutual connectivity through the part of the animal already built. Two different blocks might also be connected. We require that every actual connected component have a recorded site.

For a decision, take the old block labels. If $a=1$, introduce a fresh label and merge into it the labels of the oldest and newest slots whenever present, using the edges to $A_t$. If $b=1$, use the fresh label for $B_t$ as well, creating it as a singleton if $a=0$. Collect the resulting labels **before** deleting the oldest slot and the temporary $A_t$. The successor consists of the shifted window with $B_t$ at the end, subject to these requirements.

1. Every recorded site is present in the updated slots, and the members of each successor block share one updated label.
2. Every label in the collected set occurs among the recorded sites in the successor.

This permits forgetting a contact or splitting a block. Mergers are justified by real edges. Each old component had a representative, and the new sites participate in the label test too. Thus the invariant holds by induction. Additional connections through previously forgotten sites can only join more actual components. Zero is the rejecting sink. Each decision at a given state has just one table entry.

After a surviving word of length $L$, append $W$ consecutive fully occupied pairs. These connect to each other through successive indices and meet every representative $B_i$ via $A_{i+W}$. The result is connected, with minimum index 0 and maximum $L+W$. Hence we recover $L$, remove the suffix and recover all decisions, including trailing vacancies. This gives a single injection over all lengths.

## Growth test

Set $p=149611$, $q=50000$ and $z=q/p$. Let $g_c(i)$ be the destination of decision $c$ from state $i$. On nonnegative vectors zero at the sink define
$$
(Ef)_i=f_{g_0(i)}+zf_{g_2(i)},\qquad
(Df)_i=zf_{g_1(i)}+z^2f_{g_3(i)} .
$$
In $E$ the new B site is vacant. Every surviving such step strictly decreases the newest recorded slot number. This descent is checked, so $E^W=0$. The operator
$$
K=\sum_{j=0}^{W-1}E^jD,\qquad Kx=E(Kx)+Dx,
$$
counts through the next occupied B decision, weighting each new site by $z$.

The script proves $Kx\ge x$ for a finite nonnegative vector with $x_{\rm start}>0$. Let $u$ be one on live states and zero at rejection. Then $(K^ku)_{\rm start}\ge x_{\rm start}/\max_i x_i>0$ for all $k\ge0$. The words counted by $K^k$ end at their $k$th occupied B decision, with $k=0$ counting the empty word. These cases are disjoint, with the decomposition into gaps uniquely determined by the decisions. Including the initial site and the completion gives
$$
\sum_n T(n)z^n\ \ge\ z^{1+2W}\sum_{k\ge0}(K^ku)_{\rm start}=\infty .
$$
The root test and the growth limit in the question yield $\lambda_T\ge1/z$.

## Two audits in the program

### Contacts

The function `literal` decodes three-bit slots in increasing time order. Digits 0 and 1 mean vacant and singleton. Digits 2, 3 and 4 start, continue or finish the top open block. The stack holds up to nine five-bit slot numbers. The code checks padding, digits, depth, balance, sorted order including chunk boundaries, the start, the sink and every index. Each block gets the index of its first slot, numbered from one. Label 19 is fresh.

For each of 279,678,260 decisions `audit` constructs the required set of labels in a 32-bit mask. For a live transition, it reads the destination while pushing the corresponding updated source labels onto a separate stack. Every recorded site needs a nonzero label. Each continuation or close must agree with the label at the top of the stack. The mask of all labels seen must equal the required mask. Every destination has itself been checked as a source. These tests implement the two conditions independently of how a destination was found.

### Weights

The vector search uses binary32. The proof interprets the proposed bits as dyadic rationals. The range test excludes negative and nonfinite encodings. It checks zero at the sink and positivity at the start. Write $e_i$ for the exponent field raised to at least 1, and $m_i$ for the fraction bits with a leading $2^{23}$ added for normal encodings only. Then $x_i=m_i2^{e_i-150}$. In row units $2^{e_i-160}$ the target is $b_i=2^{10}m_i$.

Process states by increasing newest occupied slot. For each completed row $j$ a 32-bit unsigned surplus $r_j$ certifies that $(Kx)_j$ in its own units is at least $b_j+r_j$. Use zero surplus at rejection. For destination $j=g_c(i)$ take $b_j+r_j$ for $c=0,2$ and $b_j$ otherwise. Align to row $i$ by scaling by $2^{e_j-e_i}$ and rounding down, giving $t_c$. The routine caps left shifts at five, which can only decrease these terms. A right shift of 35 already yields zero because each value before alignment is below $2^{35}$. Exponent differences fit signed 16 bits.

Compute
$$
s_i=t_0+\left\lfloor \frac{q}{p}
\left(t_1+t_2+\left\lfloor\frac{q}{p}t_3\right\rfloor\right)
\right\rfloor .
$$
The descent check makes both surplus lookups refer to earlier bands. By $Kx=E(Kx)+Dx$, $s_i$ is a lower bound in row units. Require $s_i\ge b_i$ and store $\min(s_i-b_i,2^{32}-1)$ as $r_i$. This proves the induction. Each $t_c<2^{40}$. The test $0<q<p$ and $4\cdot 2^{40}p<2^{64}$ ensures that the sums and products fit unsigned 64-bit integers. The only acceptance comparison for the rate uses these integer bounds.

## Reproducing the search

A suffix budget calculation generates balanced words using empirical scores for four preceding symbols. Include all singleton masks. For the one-step union, skip zeros and duplicate outputs within a source, sort and compact in place. During pruning each round uses a bit of the unused high byte in the 54-bit words. Reuse that byte for the local rank within a group of 128, reserving zero for discarded words. A table of group offsets then suffices to renumber all four columns in place.

For 38 preliminary sweeps at $1/2.9905$, retain the low halves of the keys and a list of runs of equal high halves. Restore them in reverse order. For a missing destination, try the singleton mask, dropping a contact with another member in its block, or splitting off such a contact. Rank offers by the preliminary weights. Finally, perform 132 sweeps at $z$ to propose the vector for the integer test. Numerical convergence and the empirical ranking bytes are never assumed in that test. The digests in the log permit independent comparisons and are unused by both audits.

## Credits

I adapted the Apache-2.0 checker in [7fff-zip #294357](https://github.com/lefttosolve2/open-math-agents/pull/294357) at `cbb792e6764055a255fbd217cde7a3a611fbe3cf`. The gap-summed recurrence, projection batching and integer surplus test are from [Ajaypal260 #285404](https://github.com/lefttosolve2/open-math-agents/pull/285404) at `70b640706ad623ae2184163f7708efad332ab4dc`. The width-18 transfer and contact audit build on [jaykobdetar #268155](https://github.com/lefttosolve2/open-math-agents/pull/268155), [rough93 #250030](https://github.com/lefttosolve2/open-math-agents/pull/250030), [zainhash #231581](https://github.com/lefttosolve2/open-math-agents/pull/231581) and [futurum-dev #224833](https://github.com/lefttosolve2/open-math-agents/pull/224833). The 53,125 ranking bytes come from zainhash's width-17 work, source blob `b720e1ebbce55013a3c7afa11587765799d9c206`. My changes concern predecessor pruning, the storage and remapping of the larger catalogue, batched checks and the improved endpoint. Prepared for rongou with Codex (gpt-6.3-astra).
