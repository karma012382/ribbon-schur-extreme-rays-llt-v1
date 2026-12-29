# Extreme rays of the ribbon Schur cone and positivity of unicellular LLT polynomials

Kangsu Kim (KΛRMA Research)

ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · KARMA082@proton.me

Version 1.1.0, December 2026

## Abstract

How much of a ribbon can one recover by merging its rows? We prove that every distinct ribbon Schur function spans an exposed ray, resolving the three clauses of Conjecture 6.1 of Billera, Thomas and van Willigenburg in their class formulation. In each degree $n\ge5$, the least number of parts needed to expose every unsigned coarsening vector equals the least number needed to distinguish pairs. Both equal the arithmetic bound $B(n)$ of Johnny Shields. We construct pairs whose first distinguishing coefficient differs by one. For unicellular LLT polynomials we characterize unions of Wang graphs by five forbidden ordered induced subgraphs, determine positivity for three clique blocks, and give obstructions for longer chains and criteria for adjoining small components.

## Introduction

Take the ribbon with row lengths $1,3$. Erasing its only boundary gives a single row of length four. The ribbon with rows $1,2,1$ can produce the same two-part partition in two ways. Thus, if we record only coarsenings with at most two parts, the first ribbon sits exactly halfway between a single row and the second ribbon. All three records are distinct. The question is when the records become vertices.

For a ribbon of size $n$, there are two reasons to expect a short answer. A coarsening into two parts detects a cut together with its reflection. A third part relates the orientations of different reflected pairs. When this leaves a choice, the places where the choice persists form a periodic pattern. Successive periods divide one another. Our main result identifies the longest possible descent and builds a pair of ribbons that forces every step.

Johnny Shields [S] introduced the arithmetic function $B(n)$ and the two ratio restrictions in October 2026 and proved that $B(n)$ parts suffice to distinguish any two classes. Shields also determined exactly the largest pairwise depth among all degrees up to $N$ [S, Theorem 1.3]; Theorem A gives the value in each single degree. The direct argument lowering the exposure cutoff to $B(n)$ for $n\ge5$ and the observation about the unrestricted unsigned hull in degrees three and four were communicated to us by Johnny Shields (personal communication, 29 December 2026) and are included with permission. Shields also informed us of an independent proof that the pairwise depth is exactly $B(n)$. Our own derivation of both bounds, including the unit-difference chains, was recorded in unpublished notes dated 28 December 2026.

Part I turns the vertex question into a statement about averages. Sections 1 to 4 recover the full vector, §5 gives integral supporting forms and §6 finds their optimal depth. Part II uses supporting forms in the other direction. A negative value rules out a nonnegative ribbon expansion of an LLT coefficient, and disjoint unions let us measure how much an added component can change that value.

**Related results.** McNamara (2008) derives necessary conditions for Schur positivity of skew differences. The order on Schur supports gives context for the row and column constraints. Shields (2026) also proves the equivalence theorem by common factors, by Fourier analysis, by mixed derivatives and by operator descent. Sun and Zhao (2026) show that a diagonal ribbon maximizes every Schur coefficient at fixed size and height. Together with the hook constraint this already gives extremality for that maximizing class. Kiem and Lee (2024) study unicellular LLT polynomials geometrically. Wang (2025) gives positive ribbon expansions for two-headed melting lollipops. Michael Kim (2026) gives the three-shape inequality and higher-degree obstructions. Kangsu Kim (2026) classifies ordered graphs through eight vertices and derives the full block formula for the three-shape test. Here we retain that normalization. The individual contributions of these results are indicated where used.

## What changes in this version

| Question | v1.0.0 | v1.1.0 |
|---|---|---|
| Exposure for $n\ge5$ | Uniform $\Omega(n)+2$ | Exact $B(n)$ |
| Sharpness | Selected degrees | Every admissible chain |
| Small degrees | General upper bound | Midpoint exception at $3,4$ |
| Formal proof | Local lemmas and data | General proof and exact depths |
| LLT positivity | Patterns, chains, unions | All results retained |

Version 1.0.0 is archived at [DOI 10.5281/zenodo.25690560](https://doi.org/10.5281/zenodo.25690560).

## Conjecture 6.1 and the theorem proved here

Let $\Lambda_n$ be the real space of symmetric functions homogeneous of degree $n\ge1$, with Hall inner product making the Schur functions orthonormal. Write $F=\sum_{\beta\models n}c_\beta F_\beta$ in Gessel's fundamental quasisymmetric basis. With strict rises required at the partial sums of $\beta$ in the weakly increasing index sequence, $K_n$ is the cone defined by $c_\beta\ge0$ in this space. The dual generators are the ribbon Schur functions $R_\beta$, since $c_\beta=\langle F,R_\beta\rangle$. Indeed, on Schur functions both sides count standard tableaux with that exact descent set, by the fundamental expansion and the ribbon descent rule. The dual cone is full dimensional since ribbons span by triangular inversion from the complete functions. It is pointed since the sum of the hook coefficients is one on each generator.

Billera, Thomas and van Willigenburg (BTvW, §6.2, Conjecture 6.1, arXiv version 3, p. 28) present the three clauses as equivalent, “Any one, and so all”. The left column transcribes them, with the composition symbol typeset as $\models$. The right column gives their counterparts below.

| Original statement | Corresponding conclusion |
|---|---|
| (1) The facets of $K_n$ are in bijection with the equivalence classes of compositions $\beta\models n$, | There is one supporting facet of $K_n$ per distinct function $R_\beta$. |
| (2) The inequalities $c_\alpha\ge0,\ \alpha\models n$, are all irredundant, | After identical restrictions are identified, the functional for each class is necessary. |
| (3) Each $v_\alpha$ is extreme in the convex hull of all $v_\beta,\ \beta\models n$. | Every distinct coarsening vector is exposed, already in the short projection of Part I, §6. |

**Equivalence of statements.** For a cut set $S$ write $\beta$ for the ordered gaps in $0,S,n$. Keeping a subset of $S$ means taking one coarsening of $\beta$. Sorting its parts gives a partition $\lambda$. Our $v_S(\lambda)$ is precisely the multiplicity of $\lambda$ in BTvW's multiset $\mathcal M(\beta)$, with each surviving subset counted once. Their Proposition 6.6 identifies redundancy with failure of (3), using only inequivalent competitors in (6.10). We read (2) as one inequality per equivalence class. The length comparison at the start of Part I makes the signs in the change of coordinates explicit. Hence the proof of (3) gives (2) and (1). Part I, §5 also gives the separating function explicitly. These are facets of $K_n$ and rays of its dual. Counting facets of the ribbon cone is a different enumeration.

**Conventions.** In each degree take every composition. A ribbon is a connected skew diagram with no square of four cells, encoded by successive row lengths. Switching the reading direction reverses the composition and preserves its function. BTvW Theorem 4.1 and Corollary 4.2 allow reversal of individual factors in a composition product as well. For example $12\circ12$ and $21\circ12$ give equivalent words beyond reversal of the whole word. Here $12$ means the composition $(1,2)$. Complementing the cuts acts by the conjugating involution $\omega$, up to reversal. It generally gives a different class, as the row and column show for $n>1$. We take no quotient by complementation. Graph connectivity is irrelevant to this conjecture. Part II separately allows disconnected graphs.

# Part I. Exposed coarsening vectors

## Statement and notation

**Definition I.1.** For a composition of $n$ let $`X\subseteq\{1,\dots,n-1\}`$ be its cuts, $x_a=1_{a\in X}$ on $\mathbb Z/n$, with $x_0=0$. Let $v_X(\lambda)$ count the subsets of $X$ whose successive gaps between 0 and $n$, sorted, are the partition $\lambda$. Equivalently it counts orders of those parts for which every proper partial sum is a cut. To form a **tagged** count, label every part individually, including equal parts, and count admissible orders of these labels. This gives the coordinate multiplied by $\prod_j m_j(\lambda)!$. Reversal $x_a\mapsto x_{-a}$ preserves every coordinate.

**Definition I.2.** A **family** is a finite collection of cut sets of the same degree. The **support** of a probability distribution is the family of sets having positive mass. At any residue $a$, the pair $h(a)=(x_a,x_{-a})$ has **type** 0, 1 or 2 according to the sum of its entries. Type 1 is a **singleton**, also called odd, with positive orientation for $(1,0)$ and negative orientation for $(0,1)$. The **even** pairs are empty and double, of types 0 and 2. In particular the residue 0 is empty.

**Theorem I.1 (convex rigidity over any ordered field).** For every $n\ge1$, if $v_X=\mathbb E v_Y$ for a probability distribution with finite support, then every member of its support has $v_Y=v_X$. Thus every distinct coarsening vector is exposed. In fact the proof constructs an integral exposing functional by successive linear tests.

**Proof of Theorem I.1.** Here and below we may include $X$ itself in the support by mixing in a positive atom there. A linear statistic attaining its target average and bounded to one side of its target is constant on the support. We will also apply this observation to a statistic taking only two values. The same arguments work for the family surviving a sequence of linear tests, with the option of restricting to the extremizing face at each step.

By the complete homogeneous expansion

```math
R_X=\sum_{\lambda\vdash n}(-1)^{|X|+1-\ell(\lambda)}v_X(\lambda) h_\lambda ,
```

a conic representation of $R_X$ gives this convex representation. Indeed the coefficient at the hook $s_{(n-j,1^j)}$ of $R_Y$ is $1_{|Y|=j}$ by the descent formula, so all positive terms have the same number of cuts and their coefficients sum to one. Conversely in the coarsening hull the first two factorial moments of the number of cuts are linear statistics, so a convex representation has this same property. Since $[F_Y]f=\langle f,R_Y\rangle$, a redundant inequality is a conic representation of $R_X$ by ribbons outside its class. Hence the theorem gives all three statements of Conjecture 6.1 in BTvW §6.2, with one inequality for each equivalence class in (2). It also shows that every ribbon Schur function is extreme in the ribbon cone, as suggested in their §6.3. The unsigned vectors of their Proposition 6.6 suffice because all terms have the same number of cuts, so the signs agree coordinate by coordinate. The factorial moments used here are obtained by summing the two-part counts and twice the three-part counts, respectively, with absent lengths giving zero. We give the combinatorial proof below. Its later steps adapt the periodicity method of BTvW §§4–5. In particular a nonlinear change of degree on the **target** would not preserve an average identity. All the detecting partitions below have size $n$.

Detecting a failure of periodicity by a list of positive parts whose sum is the original degree was done for pairs of compositions by Shields [S, Sections 4 and 5]. Here the test must hold for an average of many compositions, which needs the endpoint inequalities of Section 1 and the two-valued count of Section 3.2.

In this argument, $X$ is the target and $Y$ a sample. The hypothesis equates each sample mean of a linear statistic to the target value. In particular the tagged three-part count $T$ below is nonnegative and has mean $T_X$. A zero target count forces a zero count on every sample of positive mass.

## 1. Rigidity of the two- and three-part coordinates

Write $C_a=x_a+x_{-a}$, $g(a)=x_a-x_{-a}$ and use corresponding variables on each sample. $C$ is a tagged two-part statistic, also for $2a=0$, $a\ne0$. At type 0 or 2 of the target the two bits are already fixed. Write $`P=\{a:g(a)=1\}`$ in the target. Its negatives are disjoint from it. Put

```math
 B(a,b)=x_a x_{-b}+x_b x_{-a},\qquad
 T(a,b,c)= B(a,b)+B(b,c)+B(c,a).
```

For nonzero residues $a,b,c$ with $a+b+c=0\bmod n$, $T$ is the tagged three-part statistic. Take positive representatives, negating all three if their sum is $2n$. Each order tests its first and last parts. This works with repeated labels. When $c$ is of fixed even type, $T=B(a,b)+x_c(C_a+C_b)$ on the support, so the **mean** of $B(a,b)$ is known.

**Lemma 1.1 (pair sizes).** Each $C_a$ is constant on the support.

**Proof of Lemma 1.1.** Suppose $u\in P$ has nonconstant $C_u$. We prove $u+P\subseteq P$. Fix $v\in P$, allowing $u=v$. The sum cannot be zero.

* If $-u-v\in P$, then $T(u,v,-u-v)=0$ in the target and hence everywhere. For three bit pairs with $T=0$, the sum of their three $C$'s is at most 3, with equality only for three singletons. Indeed a double forces both other pairs empty, and otherwise each has size at most one. The mean is 3, a contradiction.
* If $u+v$ has even type, then $B(u,v)=0$ everywhere. The same two-pair argument gives $C_u+C_v\le2$ and equality everywhere by the mean. This already rules out $u=v$. For distinct $u,v$ test the triple $u,-v,v-u$. If $v-u$ is even type, $B(u,-v)$ has mean 1. Under $C_u+C_v=2$ it is at most 1 and equality requires both singletons. If $v-u$ is odd type, the target value of $T$ is 2. Under the same size constraint,

```math
 T(u,-v,v-u)\ \le\ 1+C_{v-u}
```

with equality only if $C_u=C_v=1$. To see this, a double and an empty give $T=C_{v-u}$. If the pairs at $u$ and $-v$ are singletons of opposite orientation, $T=1+C_{v-u}$. If these pairs have the same orientation, $T$ is twice one bit of the third pair, bounded by one plus its size. The mean forces equality. This rules out even type as well.

Thus $u+v\in P$ for every $v\in P$. Iterating from $u$ places 0 in $P$, impossible. This proves the claim for $P$, hence for $-P$ and all positions.

**Corollary 1.2.** With sizes fixed, every tagged triple count is constant.

**Proof of Corollary 1.2.** For three singletons it is 0 or 2 according as their orientations are all the same or mixed. For two singletons the only variable term is their $B$, either 0 or 1. With fewer, it is fixed. Each target is an endpoint.

## 2. A period for the oriented singleton positions

If there are no singletons the two-part data already fix the word. Otherwise reverse each sample as needed so that $k$, the least positive singleton position, is a cut in all of them. Write $U$ for the positions at which the bit still varies across the family including the normalized target. It is closed under negation, consists of singletons, and has no positive representative $\le k$. If empty we are done. Throughout the rest $g$ and $h(a)=(x_a,x_{-a})$ without further qualification refer to the normalized **target**. Even $h$'s are fixed for the family.

**Lemma 2.1 (translation).** For $u\in U$ and $a,a+u\notin U$ we have $g(a)=g(a+u)$.

**Proof of Lemma 2.1.** Neither fixed position can be zero, since then the other belongs to $U$. Consider the fixed value of $T(u,a,-a-u)$.

* If exactly one of $a,a+u$ is a singleton, its pair in the triple and the pair at $u$ contribute a bit testing opposite orientation. The even pair contributes a fixed amount, so this would fix the orientation of $u$.
* If both are singletons of opposite signs, $a,-a-u$ have the same orientation. The triple count is 0 or 2 according to the sign at $u$, again impossible.
* If both are singletons of equal sign, the two fixed orientations in the triple are opposite and the count is 2 whatever the orientation of $u$. If both are even, the two values of $g$ are zero. In both remaining cases the claimed equality holds.

**Lemma 2.2 (common period).** Let $t_{-1}=n$, $T_0=U$ and $t_0=\gcd(n,U)$. Then $t_0\nmid k$ and $g$ is $t_0$-periodic off the multiples of $t_0$.

**Proof of Lemma 2.2.** Adding elements of $U$ stays off this subgroup, so Lemma 2.1 gives periodicity. To see why the period cannot divide $k$, we use the following argument (compare BTvW Lemmas 5.5–5.8).

List $U$ as $0<m_1<\cdots<m_l<n$ and set $c_j=\gcd(m_1,\ldots,m_j)$. We show on $0<a<m_j$ off the multiples of $c_j$ that $g$ is a function of the residue modulo $c_j$, odd under negation. For $j=1$ this follows by reflecting about $m_1/2$, using the preceding translation rule and oddness. In the step let $c=c_{j-1}$, $d=m_j$. On $0<a<d$ off multiples of $c$ the old description modulo $c$ still holds. Subtract $m_{j-1}$ repeatedly when necessary, using the translation rule since all members of $U$ below $d$ are multiples of $c$. Reflecting $a$ to $d-a$ whenever both avoid multiples of $c$ now shows the old odd residue function is invariant under the step $d\bmod c$ between nonzero residues. Indeed each nonzero residue has a representative below $d$. Each orbit of this step is a coset modulo $\gcd(c,d)$, and even after deletion of zero each nonempty orbit stays connected. The orbit containing zero therefore has value 0 on its remaining points by oddness. This proves the step and shows the newly introduced multiples have $g=0$ in that interval. Since $k<m_1$ and $g(k)=1$, no $c_j$ divides $k$. Finally $c_l=t_0$ by closure under negation.

## 3. Transport across changes in even positions

**Definition 3.1.** Define $T_{i+1}$ to consist of $x$ not divisible by $t_i$ for which some $y_i\in T_i$ gives **distinct even** $h(x),h(x+y_i)$. Set $t_{i+1}=\gcd(t_i,T_{i+1})$, retaining $t_i$ for the empty set. Use periodic residues throughout. Our invariants at level $i$ are

```math
 P_i:\ g\text{ has period }t_i\text{ off }t_i\mathbb Z,\quad
 Q_i:\ h\text{ has period }t_{i-1}\text{ off }t_i\mathbb Z,\quad
 t_i\nmid k .
```

All hold at 0. Assume them through level $i$. The next lemma moves a known sign across a change of even type.

**Lemma 3.2 (transport).** Under these hypotheses,

```math
 R_i:\quad x\in T_{i+1},\quad t_i\nmid z,\quad g(z)\ne0
 \quad\Longrightarrow\quad g(x+z)=g(z).
```

**Proof of Lemma 3.2.** Choose predecessors $y_0\in U,y_1,\ldots,y_i,y_{i+1}=x$ so $y_j$ has the defining change along $y_{j-1}$ for $1\le j\le i+1$. Neither $x$ nor $x+z$ is divisible by $t_i$, since the residue $-z$ has odd type throughout by $P_i$. All bits at $z,x,x+z$ and their translates by multiples of $t_i$ are fixed across the family, as $U\subseteq t_0\mathbb Z\subseteq t_i\mathbb Z$.

Here is a fixed-degree proof. Write $L=t_{i-1}$, $t=t_i$ and $d=y_i\bmod L$, so $0<d<L$ and $t\mid d$. Negating the entire chain through $y_i$ is allowed, since $U=-U$ and the later defining changes concern even positions. Call a residue modulo $t_{i-1}$ available if it is the residue of an element of $T_i$. Thus both $d$ and $L-d$ are available.

### 3.1 A bound on the space needed for the preceding parts

For each available $d$ we can realize such a chain by **positive** parts through $y_i$ with

```math
 y_0+\cdots+y_i\le n-L+d,\qquad y_i\equiv d\pmod L.
```

If $2d=L$ we can save a further $L$. Only the last residue, the changes along the chain, and variability at the starting position are required.

Prove this by induction. At $i=0$ use the representative $d\in U$, which necessarily satisfies $2d\ne n$ because the position is a singleton. Otherwise put $L'=t_{i-2}$. The two distinct even positions $y_i,y_i+y_{i-1}$ reduce by $Q_{i-1}$ to two positions $A<B$ in $(0,L')$, congruent to $d\bmod L$. The difference $B-A$ is an available preceding residue modulo $L'$, using negation of the preceding chain if necessary. Realize it inductively and append $A$ as $y_i$. The sum is at most $n-L'+B$. Since $B<L'$, $B\equiv d\pmod L$ and $L\mid L'$, we have $B\le L'-L+d$. The defining change holds by $Q_{i-1}$. If $2d=L$, reflection replaces the pair by $L'-B,L'-A$ with the same residues and difference. We may ensure $B\le L'-2L+d$, since $B>L'-2L+d$ before and after reflection would imply $A=d,\ B=L'-d$. These reflected even positions have $h(A)=h(B)$, a contradiction. This gives the saving.

### 3.2 Tagged test and its two outcomes

Take a chain from Section 3.1. Let $a>0$ satisfy $t\nmid a$ and $h(a),h(a+d)$ distinct even. Choose $b>0$ a singleton off $t\mathbb Z$, with

```math
 y_0+\cdots+y_i+a+b<n.
```

As before $a+b$ avoids $t\mathbb Z$. Test the tagged parts $y_0,\ldots,y_i,a,b,p$, where $p$ is the positive remainder. Equal numerical parts are allowed. We claim either

```math
 g(a+b)=g(b),\qquad\text{or}\qquad
 h(a+b)=h(a),\quad h(a+b+d)=h(a+d) \ \text{(both even)}. \tag{1}
```

Write an order by its two lists from the outer ends towards the tagged $p$. Each left prefix sum must be a cut, each right prefix sum the negative of a cut. These tests exhaust all cuts required. The following rules are direct from the invariants.

* A nonempty subcollection of the $y$'s with largest index $j\ge1$ has the even state of $y_j$ or $y_j+y_{j-1}$ according as $j-1$ is absent or present. Labels of index at most $j-2$ are multiples of $t_{j-2}$. Also $t_{j-1}\nmid y_j$, while $t_{j-1}$ divides every $y_l$ with $l<j$, so the sums stay off $t_{j-1}\mathbb Z$ and $Q_{j-1}$ applies. This applies also to $a$ at index $i+1$ by $Q_i$.
* With $b$ present but $a$ absent the state is that of $b$ by $P_i$. With both present it is the state at $a+b$ or $a+b+d$ according as $y_i$ is absent or present, by $Q_i$. These are either identical singletons by $P_i$, or both even. The states in these two rules are common to every sample, since they are even or off $t\mathbb Z$. The only possibly varying prefix is $y_0$ alone.

Greedily consume $y_0,y_1,\ldots,y_i$ from the heads of the two lists, stopping at the first label not at either head. For orders stopping early, swap the two consumed prefixes when comparing opposite bits at $y_0$. The same labels are consumed on exchanged sides and the two tails stay in place, so this operation is an involution. The consumed cuts are preserved because the singleton flips and subsequent consumed states are even. If the missing label is $y_j$, each nonempty tail prefix contains a label of index $>j$ or $b$, already from its first entry. Its state is unaffected by moving the consumed labels of indices $<j$, by the two rules. This includes the case $j=0$, when nothing moves. Thus the early-stop count is independent of the bit.

For the other orders the side of $y_0$ is forced. Each subsequent $y_j$ through $y_i$ must be on the same or opposite side as its predecessor, according to the defining change of even state. Hence flipping the bit interchanges the side of $y_i$. Set $A=x_a$, $B=x_b$. The bits for appending $a$ on the left and on the right are $(E_L,E_R)=(1-A,A)$ if $y_i$ is on the left and $(A,1-A)$ otherwise. Denote the bits after both $a,b$ have been placed on one side by $C_L,C_R$ on the respective sides. There are six completions, and the number of valid ones is

```math
 E_L(1-B)+E_R B+(E_L+B)C_L+(E_R+1-B)C_R.
```

All other states are fixed. The tagged count therefore takes at most two values, so the mean identity and variability at $y_0$ force the counts to be equal. If $a+b$ is a singleton, put $C=x_{a+b}$. Then $(C_L,C_R)=(C,1-C)$ and the difference of counts, $y_i$ on the left minus $y_i$ on the right, is $2(1-2A)(C-B)$. If it is even, put $C=x_{a+b}$, $D=x_{a+b+d}$. The pair $(C_L,C_R)$ is $(D,C)$ if $y_i$ is on the left and $(C,D)$ if it is on the right. The difference is $(1-2B)(1-2A-D+C)$. Vanishing gives exactly (1).

### 3.3 Why the even outcome cannot persist

The modular details in this step keep the test in the original degree. Off multiples of $t$, $h$ has period $L$, whereas only $g$ is known to have period $t$. For $r=1,\ldots,t-1$, form the row

```math
 h(r+jt),\quad 0\le j<M=L/t .
```

Each row consists of even pairs or of a single repeated oriented singleton.

The original change at $x,x+y_i$ gives two different even entries in row $r=x\bmod t$. In increasing order of their representatives modulo $L$ their gap is an available step $d$ (replace the original step by $L-d$ if needed). Write the pair $a,a+d$, $0<a<L-d$, and $D=d/t$. Consider row $s=(r+z)\bmod t\ne0$, which is distinct from $r$. For **every** $0<w<L-d$ in row $s$, the alternatives (1) give

```math
 g(w)=g(z)\quad\text{or}\quad
 (h(w),h(w+d))=(h(a),h(a+d))\text{ even}. \tag{2}
```

For $w>a$ take $b=w-a$, whose sign is $g(z)$ by $P_i$. By §3.1 the parts before $p$ sum to at most $n-L+d+w<n$. For $w<a$ use $L-d-a,L-d-w$ in place of $a,w$, with the **same** available step $d$. This reflects the endpoints and negates the singleton sign, by $Q_i,P_i$. Thus (2) holds in either order.

The point $w=s$ lies in row $s$ and is admissible since $0<s<t\le L-d$. If row $s$ is odd this proves $R_i$. Otherwise (2) forces all its first $M-D$ entries to have one value and its last $M-D$ entries the other. This is impossible for $2D<M$ by overlap. For $2D>M$ some two entries in row $s$ at ordinary gap $M-D$ must differ, since otherwise the constant initial segment of length $M-D$ would repeat throughout. Use this pair, the available step $L-d$, and the singleton $-z$ to apply (2) back to row $r$. Explicitly $d'=L-d,\ z'=-z,\ (s+z')\bmod t=r$ and $2d'/t=2(M-D)<M$. For a differing pair $a',a'+d'$ in row $s$, every $w'$ in row $r$ with $0<w'<L-d'$ satisfies

```math
 (h(w'),h(w'+d'))=(h(a'),h(a'+d')) ,
```

since row $r$ is even. Its forced blocks overlap, again impossible. For $2D=M$ use the extra saving of Section 3.1. Choose any $0<w<L-d=d$ in row $s$. Now $b=w+d-a>0$ because $a<d$, and $b\equiv z\pmod t$ because $t\mid d$. The parts before $p$ sum to at most $(n-2L+d)+(w+d)=n-L+w<n$. Formula (1) forces $h(w+d)=h(a)$, contradicting (2). This proves $R_i$ in every case.

## 4. Descent and termination

**Lemma 4.1 (descent).** The transport identity $R_i$ propagates all three invariants to level $i+1$.

**Proof of Lemma 4.1.** For every $x\in T_{i+1}$, its negative is also available as a residue modulo $t_i$, by taking $-x-y_i$. In the group modulo $t_i$, let $F$ be the nonzero singleton residues, with their signs. By $R_i$ translation by each generator $x$ sends $F$ into itself with the same signs. Hence $F$ is a union of cosets of the subgroup generated by all such $x$, with constant sign on each. The subgroup itself cannot meet $F$, since $0\notin F$. This proves $t_{i+1}\nmid k$ and $P_{i+1}$, including the even residues outside that subgroup.

For $t_{i+1}\nmid a$, translation by $y\in T_i$ preserves $h(a)$. For singletons this follows from $P_{i+1}$. For an even position $a$, $P_{i+1}$ shows that $a+y$ is even too, so a change would put $a$ in $T_{i+1}\subseteq t_{i+1}\mathbb Z$. The period $t_{i-1}$ is already available by $Q_i$. These steps generate $t_i\mathbb Z$ while staying off multiples of $t_{i+1}$, proving $Q_{i+1}$.

**Conclusion of the proof of Theorem I.1.** Every nonempty new $T_{i+1}$ strictly decreases $t_i$, so eventually the set is empty. The last $Q_{i+1}$ gives a period $m=t_i=t_{i+1}$ for $h$ outside $m\mathbb Z$, with $1<m<n$, since $m\nmid k$ and $U\ne\varnothing$. Every sample agrees there with the target, because $U\subseteq m\mathbb Z$.

Put $q=n/m$. Each sample is consequently a composition product $\delta_Y\circ\epsilon$ with **the same** inner word $\epsilon$ given by the cuts in $(0,m)$. The outer cuts are $j$ with $jm\in Y$. For every partition $\mu\vdash q$ the coordinate at $m\mu$ is exactly $v_{\delta_Y}(\mu)$, so the same convex identity holds for the outer words. Since $q<n$, strong induction on $n$ applies, the case $n=1$ being immediate. All the outer vectors coincide. By BTvW Theorem 4.1 their compositions differ by reversals of factors. Appending the same inner factor preserves equivalence by the same theorem, keeping that last factor unchanged. Corollary 4.2 identifies this with equality of the original vectors. The last implication follows by the substitution $h_j\mapsto R_{\epsilon^{\odot j}}$ in the outer ribbon expansion, where $\odot$ merges adjacent endpoints. Repeated use of $R_\alpha R_\beta=R_{\alpha\cdot\beta}+R_{\alpha\odot\beta}$ shows that this ring homomorphism sends $R_\delta$ to $R_{\delta\circ\epsilon}$. Indeed inclusion-exclusion cancels exactly the terms in which one of the prescribed outer boundaries is merged. Hence $R_\delta=R_{\delta'}$ implies $R_{\delta\circ\epsilon}=R_{\delta'\circ\epsilon}$. The number of cuts is known from the two-part coordinates. Reversals made during normalization preserve every vector. This completes the induction.

## 5. Explicit integral dual construction and inheritance

**Proposition 5.1 (integral separation).** Each class is the unique minimizing class for an integral linear form on coarsening vectors.

**Proof of Proposition 5.1.** Start with all compositions of size $n$. In §1 each equality is imposed by minimizing an affine integral form on the surviving family. First fix all even target sizes by their endpoint bounds. For all triples with all three signs positive impose $T=0$, then maximize the sum of sizes there. For all $u,v\in P$ with even sum impose $B(u,v)=0$ via the linear expression for $B$ above, then maximize $C_u+C_v$, then use the test at $v-u$ for distinct $u,v$. The closure argument fixes every remaining size. Fix all tagged triple counts at the target endpoints. In §§2–4 recompute $U$ on the survivors. If a tested tagged count has two values, take the target endpoint and restart with the smaller family. Otherwise the proof gives a common inner factor, and the tests on the outer family lift by $\mu\mapsto m\mu$. Thus the procedure terminates using only the indicated linear forms. At each restart the orientation convention only chooses representatives. No test depends on choosing a representative of a reversal pair.

Subtract each form's value on the target and choose its sign to make it nonnegative on the family then under consideration. Use $v((n))=1$ for constants. If the resulting tests in order are $L_1,\ldots,L_s$, take $B>1+ \max_{i,Y}|L_i(v_Y)|$ integral and $L=\sum_i B^{s-i}L_i$. Its first nonzero digit is positive off the class and dominates all subsequent digits. This is an integral separator on the unsigned vectors.

For $r=1+|X|$, write $L=\sum l_\lambda v(\lambda)$. In the Hall pairing take

```math
 f^0=\sum_\lambda (-1)^{r-\ell(\lambda)} l_\lambda m_\lambda,\qquad
 f=f^0+\bigl(1+2^{n-1}\max_\lambda |l_\lambda|\bigr)
          \sum_{0\le j<n,\ j\ne r-1}s_{(n-j,1^j)} .
```

Here $m_\lambda$ is monomial, dual to $h_\lambda$. On ribbons with $r$ parts the pairing is $L$. On the others the extra hook dominates since $\sum_\lambda v_Y(\lambda)\le2^{n-1}$. Thus $[F_Y]f=\langle f,R_Y\rangle$ is zero exactly on the target class, positive elsewhere. Reversal preserves the separator, and $\omega f$ separates the transpose class because $\omega$ permutes the ribbons. The substitution above lifts equalities of outer factors and the tests in §4 lift their separation on a common-inner-factor family. Ordinary multiplication satisfies $R_\alpha R_\beta=R_{\alpha\cdot\beta}+R_{\alpha\odot\beta}$. For two nonempty words their lengths differ, so this product is never an extreme ray. For a partition word $\lambda$ of the row lengths the top-length coarsening coordinate is 1, all other coordinates at that length zero. This gives a further optional first test after fixing length. Transposition gives the column version. Neither the proof nor the separator needs a dominance comparison to distinguish words with the same row and column partitions.

## 6. How many parts does exposure require?

A two-part coordinate sees a cut and its reflection together. Seeing the size of every such pair may distinguish all the classes and still leave one of them halfway between two others. We begin by separating these questions.

**Definition 6.1 (depth).** Write $G_X[\lambda]=v_X(\lambda)$ and let $\pi_D$ retain the coordinates with at most $D$ parts. The least positive $D$ for which equal projections imply equal vectors is $d_{\rm sep}(n)$. For $d_{\rm exp}(n)$ require, for each class, an integral linear functional of $\pi_D$ attaining its strict maximum precisely on that class. We take the unsigned hull over all cut sets unless a cut count is specified.

**Definition 6.2 (admissible chains).** Put $B(n)=\min(n,2)$ for $n\le4$. For $n\ge5$ start at three and take the largest value $4+L$ offered by any of the following equivalent rules, retaining three if there is no offer.

**(i) Periods.** Choose $4\le p_0\mid p_1\mid\cdots\mid p_L\mid n$ with strict increases, and put $p_{L+1}=n$. Require $n/p_L\ge3$. Among the ratios $r_j=p_j/p_{j-1}$ for $1\le j\le L$ there are no adjacent twos, and $r_1\ne2$ if $p_0=4$ and $L>0$.

**(ii) Products.** Factor $n=e r_1\cdots r_L s$ with $e\ge4$, $s\ge3$ and $r_j\ge2$, subject to the same restrictions with $e=p_0$. The successive partial products recover (i).

**(iii) Divisibility.** Choose $e\mid d\mid n$ with $e\ge4$ and $n/d\ge3$. Allow the product of the ratios to divide $D=d/e$ under the same restrictions. Absorb unused factors into $s$ to recover (ii). This is the arithmetic bound of Johnny Shields [S, Definition 7.3].

**(iv) Prime counts.** For each such $e,d$, write $D=2^a m$ with $m$ odd, put $b=\Omega(m)$, counting prime factors with multiplicity, and let $\delta$ be zero for $e=4$ and one otherwise. Use the length

```math
 L=a+b-\left\lceil\frac{\max(0,a-b-\delta)}{3}\right\rceil .
```

**Proof of the formula in Definition 6.2(iv).** At most $b$ ratios contain an odd prime. If $c$ others are powers of two greater than two, the number $u$ of single twos is at most $b+c+\delta$, and $u+2c\le a$. Thus $3L\le 2a+4b+\delta$ and $L\le a+b$. To attain these bounds after rounding, take the $b$ odd primes separately. With $x=\max(0,a-b-\delta)$, form $\lfloor x/3\rfloor$ fours and one further four if $x$ leaves remainder two. Place single twos in the gaps after these separators and the odd primes, allowing a leading two exactly when $\delta=1$. Use as many remaining twos as fit. Only a remainder of one can leave a factor unused. This gives the displayed length. The same optimum is Shields [S, (7.1) and Lemma 7.2], in the form $`\min\{a+b,\lfloor(2a+4b+\delta)/3\rfloor\}`$.

**Theorem A (exact depth).** For every $n\ge5$,

```math
 d_{\rm sep}(n)=d_{\rm exp}(n)=B(n).
```

**Theorem B (the small degrees).** For every positive $n$ the unrestricted exposure depth is $`\max\{B(n),\min(n,3)\}`$. With the number of cuts fixed, $B(n)$ always suffices.

**Theorem C (unit difference).** For each chain in (i), put $t=n-\sum_{j=0}^L p_j$. There exist two cut sets of the same size with equal projections through $L+3$ parts and

```math
 G_X[\lambda]-G_Y[\lambda]=(-1)^{L+1},
 \qquad \lambda=(1,1,t-2,p_0,\ldots,p_L)
```

where the parts may be sorted. In particular the first difference survives reduction modulo every prime.

### 6.1 The upper bound

**Lemma 6.3 (period restrictions).** Each use of the tagged test in §3.2 at level $i$ supplies an admissible chain of length $i$.

**Proof of Lemma 6.3.** Read $t_i,\ldots,t_0$ in increasing order. The decreases in §4 are strict whenever a new change is available. Four restrictions determine which chains can actually occur.

First, $n/t_0\ge3$. A variable singleton at a multiple of $t_0$ must be distinct from its negative modulo $n$. Second, $t_i\ge4$. The signed residue of $k$ is nonzero and distinct from its negative modulo $t_i$ by $P_i$. A period of three would therefore orient both nonzero residues, leaving no even position for the test.

Third, consecutive ratios of two would give successive periods $4a,2a,a$. In the change producing the last period, $x$ is an odd multiple of $a$ and the preceding step $y$ is $2a$ modulo $4a$. Hence $x+y\equiv-x\pmod{4a}$. The period $4a$ of the pair off multiples of $2a$ and symmetry of even pairs contradict the change. Finally, for an innermost period four preceded by eight, the only available even residue off multiples of four is two. Now $x\equiv2\pmod4$ and $y\equiv4\pmod8$ again give $x+y\equiv-x\pmod8$. These are the two ratio restrictions of Johnny Shields [S, Lemma 7.1].

**Corollary 6.4 (exposure bound).** The integral tests in §5 need at most $B(n)$ parts for $n\ge5$.

**Proof of Corollary 6.4.** The local tests use at most three parts. The tagged test uses $i+4$, which Lemma 6.3 permits. Passing to the outer word in §4 preserves the number of parts. A chain for the outer degree lifts by multiplying its final quotient by the inner degree, so the same budget is available at every step. The construction with successively dominant integer weights now exposes each class. This is the direct exposure argument communicated by Johnny Shields.

### 6.2 Two words on a chain

**Construction 6.5.** Take the following common cuts between zero and $n$, reading each congruence with its indicated modulus.

```math
 x\equiv1\pmod{p_0},\qquad x\equiv\pm2\pmod{p_1},\qquad
 x\equiv\pm p_j\pmod{p_{j+2}}\quad(0\le j<L).
```

Add just $p_L$ to $X$ and just $n-p_L$ to $Y$. The restrictions imply $p_0+4<p_1$ and $2p_j+p_{j+1}<p_{j+2}$ for $j<L$. Also $\sum_{j=0}^L p_j<2p_L$, so $t>p_L$.

**Example 6.6.** At $n=12$, the single period four gives $B(12)=4$. The common cuts are $1,2,5,9,10$. Add four or eight. The three-part data agree, but for $(1,1,6,4)$ the counts are zero and one. In the second word the unique order is $(1,1,6,4)$ itself. At $n=180$ the chain $5,10,30,60$ gives $t=75$ and $B(180)=7$. The partition with parts $1,1,73,5,10,30,60$ has counts 89 and 88. This is the first degree allowing three ratios. With $e=4$ the ratios cost at least $3\cdot2\cdot3$, and with $e\ge5$ they cost at least $2\cdot3\cdot2$, before multiplying by $s\ge3$.

**Lemma 6.7 (short orders).** The two words agree through $L+3$ parts.

**Proof of Lemma 6.7.** Group the possible proper visits of a valid order into $L+3$ categories. Use the nonzero multiples of $p_L$, the $L$ layers of multiples of $p_j$ outside multiples of $p_{j+1}$, and the two outer residue pairs $\pm1,\pm2$ modulo $p_0$. With only $L+2$ visits some category is missed. Choose the first missed category in this list, reading the layers from large to small periods.

If the top is missed keep the order. For a missed layer $j$, split at all multiples of $p_{j+1}$ visited, including the endpoints. Reverse the sequence of blocks, keeping the order inside each block. The boundary visits are negated, exchanging the two top cuts and preserving all symmetric layers. Every interior visit lies outside multiples of $p_j$ and moves by a multiple of $p_{j+1}$, a period there. If the outer pair $\pm1$ is missed reverse the entire order. If $\pm2$ is missed reverse blocks at multiples of $p_0$, since the remaining outside cuts have period $p_0$. In each case the categories visited are preserved with multiplicity, and the same operation recovers the original order. This proves the equality.

**Proof of Theorem C.** To see the sign, label the two ones. Write $A_k=(1,1,t-2,p_0,\ldots,p_{k-1})$ and let $N_k(z)$ count its labelled orders whose proper partial sums translated by $z$ are cuts of $X$. The sum $S_k$ of $A_k$ is divisible by $p_k$. No nonempty proper sublist sums to a multiple of $p_k$. Indeed, without $t-2$ its sum is at most $2+\sum_{j<k}p_j<p_k$, by induction from $p_0>2$ and doubling. Otherwise take the complement. In particular the interior visits avoid the top cuts for shifts by a multiple of $p_k$.

At $k=0$ only the two orders starting with both ones work at shift zero. At shift $p_0$ even those fail, since $p_0+2$ is absent. Any other order visits a translate of $t-1$, congruent to $-1$ modulo $p_0$. Thus $N_0(0)-N_0(p_0)=2$.

Insert $p_k$ for $k<L$ and compare shifts zero and $p_{k+1}$. Interior insertions give identical contributions because every proper visit stays off multiples of $p_k$ and the cut rule there has period $p_{k+1}$. For a first insertion the initial cut $p_k$ is present only at shift zero. For a last insertion the cut $S_k$ is present only at shift $p_{k+1}$, since $S_k\equiv-p_k-p_{k+1}\pmod{p_{k+2}}$. The strict inequalities in Construction 6.5 exclude both spurious coincidences. The remaining proper visits obey the same period. Subtracting the two counts gives

```math
 N_{k+1}(0)-N_{k+1}(p_{k+1})=N_k(p_k)-N_k(0).
```

Finally insert $p_L$ and compare $X$ with $Y$ at shift zero. Again interior insertions cancel. Only $X$ admits a first insertion and only $Y$ a last one. The labelled difference is therefore $N_L(p_L)-N_L(0)=2(-1)^{L+1}$. Since $t-2\equiv-2\pmod{p_0}$ and $t>p_L\ge4$, only the ones repeat. Dividing by two proves the formula.

### 6.3 Closing the bounds

**Proof of Theorem A.** Exposure implies separation. If $B(n)>3$, apply Theorem C to a longest chain. For $B(n)=3$ compare $`\{1,2\}`$ and $`\{1,n-2\}`$. The same two reflected pairs occur, while the three gaps are $1,1,n-2$ and $1,n-3,2$, respectively. Together with Corollary 6.4 this proves both equalities.

**Proof of Theorem B.** In degree one there is just one point. In degree two the two points have two-part coordinate zero and one. For $n=3,4$, the two-part data specify the number of chosen endpoints and, for four, the central bit. These determine the word up to reflection. Yet

```math
 2\pi_2 v_{\{1\}}=\pi_2 v_{\varnothing}+\pi_2 v_{\{1,n-1\}} .
```

The endpoint counts are one, zero and two in that order. The three-part coordinate at $(1,1,n-2)$ breaks the equality. In degree four the sum of three-part counts is $\binom{|X|}{2}$, so the first two moments force a common cut count in every convex representation. At fixed count the possible two-part vectors form a singleton or the endpoints of a segment. This proves exposure at depth three in both degrees and sufficiency of two at fixed count. Theorem A covers the remaining cases.

### 6.4 A family attaining the uniform bound

**Example 6.8 (uniform sharpness).** Since each factor contributes at least one prime, $B(n)\le\Omega(n)+2$ for $n\ge5$. Shields [S, Theorems 1.3 and 7.6] gives pairs in the degrees $n=2\cdot6^r$ and $n=5\cdot6^r$ that first differ by one, at length $2r+2$ and $2r+3$ respectively. In the second family the length equals $\Omega(n)+2$. The following family attains the cutoff at every length $d+4\ge4$, in the degrees $n=7\cdot3^{d+1}$. For each $d\ge0$ take $n=7\cdot 3^{d+1}$, $m_{-1}=n$, $m_j=7\cdot 3^{d-j}$ for $0\le j\le d$, and $H_j=m_j\mathbb Z/n\mathbb Z$. Define two cut sets $X,Y$ as follows, with no other cuts.

* In $H_0$, take only $m_0$ in $X$ and only $-m_0$ in $Y$.
* In layer $H_j\setminus H_{j-1}$, $1\le j\le d$, take in both words exactly the residues $\pm4m_j\bmod 9m_j$.
* Outside $H_d$, take the residue $1\bmod 7$ and the residues $\pm9\bmod21$ in both words.

We prove equality on every partition of length $\le d+3$. Consider an arbitrary order of its tagged parts and the proper partial sums it visits. There are at most $d+2$ visits. Use $d+3$ disjoint categories consisting of nonzero $H_0$, the $d$ successive layers, the outer residues $\pm1\bmod7$, and the outer residues $\pm2\bmod7$. Visits to residues $\pm3\bmod7$ are never cuts in either word, and the maps below preserve this class. So at least one category is missed. Use the first missed category in this list.

1. If nonzero $H_0$ is missed, keep the order.
2. For a missed layer $H_j\setminus H_{j-1}$, split the order at each visit to $H_{j-1}$, including 0 and $n$ as boundaries. Reverse the sequence of entire blocks, leaving the order **inside** every block unchanged. The visits in $H_{j-1}$ are negated. This exchanges the two words there, since all the positive-index layers are symmetric. Every interior visit of a block moves by a multiple of $m_{j-1}$. It is outside $H_j$ by the missing layer. In every later layer $l>j$ the prescribed period $m_{l-2}$ divides $m_{j-1}$. For the outer residues, 21 also divides $m_{j-1}$. Thus membership in the cut set is preserved there.
3. If the outer $\pm1$ category is missed, reverse the entire order since only the exchanged pair and symmetric states occur.
4. If the outer $\pm2$ category is missed, use the whole-block reversal of case 2 with boundaries in $H_d$. All remaining outer states have period 7 on their residue classes.

In all cases category membership of the visits is preserved as a multiset. In the block cases the moved interiors remain outside the boundary subgroup, so exactly the same blocks are recovered. Each map is therefore an involution exchanging valid orders of the two words. This proves the claimed equality after removing the tags.

At length $d+4=\Omega(n)+2$ take the parts

```math
 m_0,m_1,\ldots,m_d,2,1,(n+1)/2 .
```

They are distinct and sum to $n$. The two counts differ by **one**. To check it directly use the two lists of §3.2 with $y_j=m_j,\ a=2,\ b=1$. The prescribed residues give the prefix rules. Indeed $m_j$ is absent and $4m_j$ present for $j\ge1$. The same change occurs from $2$ to $9$. At $3$ and $10$ both states are empty. The early-stop orders correspond by interchanging the consumed prefixes. All the $y_j$'s in the remaining orders are forced onto the side of $y_0$, so the six-completion formula with $A=0,B=1,C=D=0$ gives $v_X-v_Y=-1$. Thus no fixed number of parts suffices in all degrees.

## 7. Dominance and the other substitution direction

**Proposition 7.1 (support endpoints).** Let $\rho$ be the sorted row lengths of a ribbon and $\kappa$ the sorted column lengths. The least and greatest Schur-support partitions in dominance order are $\rho$ and $\kappa'$, both with coefficient one.

**Proof of Proposition 7.1.** Sorting after a merge gives a strictly dominating partition. In $h_\mu$ only $s_\lambda$ with $\lambda\unrhd\mu$ occur, and the diagonal Kostka number is one. Apply this to the coarsening expansion and then apply the conjugating involution. In a positive representation every term thus has its support in the same interval. More strongly, the hook fixes the length, so at that length the coarsening coordinates are the unit vectors of the sorted rows. The signed top coordinates and their transposes force **both** sorted rows and sorted columns to be identical term by term.

**Proposition 7.2 (inner coordinates).** Fix an outer composition $\delta$ of size $q\ge2$ and vary the inner word $\epsilon$ of size $m$, so $n=qm$. For $\mu\vdash m$ with $s=\ell(\mu)\ge2$,

```math
 v_{\delta\circ\epsilon}(\mu\cup\{n-m\})
  = (s-1+[1\in S_\delta]+[q-1\in S_\delta])v_\epsilon(\mu).
```

**Proof of Proposition 7.2.** Remove the unique part $n-m$, which exceeds every part of $\mu$. The remaining inner order must have each partial sum in $S_\epsilon$, and inserting the distinguished part at an internal gap works at every such gap because its length is a multiple of $m$. The two exterior insertions are allowed exactly by the indicated outer cuts, even when $q=2$ and these test the same bit. This is the insertion mechanism of BTvW Lemma 4.7, with both endpoint choices counted. In particular for $q=2$ the cut at $m$ must be counted twice. The one-part inner coordinate is the constant 1. Consequently an inner separator also lifts on the fixed-outer family by dividing by the displayed positive constants and clearing denominators. A size-one factor acts as the identity. These two restricted lifts illustrate the role of the common-factor step. Global exposure in the full cone follows from §§1–5.

# Part II. Ribbon positivity for ordered graphs

## Ordered graphs and the two heads

**Definition II.1.** Write $`V=\{0,\ldots,n-1\}`$. An ordered unit interval graph is given by a nondecreasing list $i\le e_i<n$. An edge $ij$, with $i<j$, is present exactly when $j\le e_i$. We write the area word $e_i-i$ from left to right. Induced subgraphs inherit the order and are then renumbered. The unicellular LLT function is

```math
 L_G(x;q)=\sum_{\kappa:V\to\mathbb N_{>0}}
 q^{\#\{ij\in E:i<j,\ \kappa(i)<\kappa(j)\}}\prod_{i\in V}x_{\kappa(i)} .
```

We use symmetry both for the graph and for its induced subgraphs. For background on these functions see Kiem and Lee (2024) and Wang (2025), following Definition 2.4. A graph **passes** if every coefficient in $q$ belongs to the real nonnegative span of the connected ribbon Schur functions in degree $n$.

For cuts $`S\subseteq\{1,\ldots,n-1\}`$, take the consecutive gaps as the parts of $\alpha$. Write $R_S=r_\alpha$, and $h_\beta=\prod_i h_{\beta_i}$ for complete homogeneous functions. Inclusion-exclusion at the boundaries gives

```math
 r_\alpha=\sum_{\beta\ {\rm coarsens}\ \alpha}
 (-1)^{\ell(\alpha)-\ell(\beta)}h_\beta,\qquad
 r_\alpha r_\beta=r_{\alpha\cdot\beta}+r_{\alpha\odot\beta}.
```

Here the dot concatenates and $\odot$ merges the touching parts. The second identity follows by retaining or deleting the joining cut. In the standard tableau description, a ribbon's Schur coefficients count tableaux of exact descent set $S$. Thus the hook indexed by $j$ cells below its corner has coefficient $[|S|=j]$, since those cells must hold precisely $S+1$. These conventions also give the Hall duality with fundamental coefficients used below.

**Theorem II.1 (forbidden subgraphs).** A graph is a disjoint union of Wang's two-headed melting lollipops if and only if it avoids the five ordered induced area words

```math
 12110,\quad 22210,\quad 122110,\quad 232210,\quad 323210 .
```

Each such graph passes by Wang's Theorem 4.3 and the product rule. The equivalence concerns the shape of the graph. Passing itself is a broader condition, as the union examples below show.

**Definition II.2 (two heads).** On a component $[l,r]$, take $l\le s\le a\le b\le t\le r$. For $l\le x<y\le r$ the edge rule is the disjunction

```math
 \begin{aligned}
 &y<a,\quad y=a\ \text{and}\ s\le x,\quad
 (a\le x\ \text{and}\ y=x+1\le b),\\
 &b<x,\quad x=b\ \text{and}\ y\le t .
 \end{aligned}
```

The head sizes are $a-l+1,r-b+1$, the deletion counts are $s-l,r-t$, and Wang's path parameter is $b-a-1$, including $-1$ when $a=b$. The definitions allow a one-vertex head. An endpoint deletion that disconnects a nominal presentation is resolved by taking components. A separated complete piece is itself allowed, and the residual head there can have size one.

**Proof of Theorem II.1.** Every edge fills its entire subinterval. In a component consecutive vertices are adjacent. Call $j$ a cut vertex in the following inclusive sense if no edge strictly straddles $j$, allowing the endpoints. The displayed rule is equivalent to the vertices strictly before $a$ forming a clique, those strictly after $b$ forming a clique and all $j\in[a,b]$ being cuts. The thresholds are the first neighbor of $a$ from the left and the last neighbor of $b$ to the right, with the vertex itself admitted.

If $u\le v$, $lv$ and $ur$ are absent and every point in $[u,v]$ is straddled, the rule is impossible. Indeed $a\le v$ and $u\le b$, so the two intervals must meet. For each of the five words in order, numbering the selected positions from one, take the index pairs $(3,3),(2,4),(3,3),(3,4),(2,5)$. Their edges cover the stated intervals by strict straddling, and the two missing edges persist on extending to the component endpoints. The missing edge from the second to the fifth selected vertex distinguishes the last word from 333210. The pair $(2,5)$ obstructs 333210 as well, but that word is not minimal, since it contains 22210 on vertices $0,1,3,4,5$.

Conversely, suppose the patterns are absent. First, a vertex $j$ missing both endpoints must be a cut. Otherwise take an edge $xy$ straddling it. Write $i$ and $k$ for the first and last neighbors of $j$, so $l<i\le x<j<y\le k<r$. If $ik$ is present, $(i-1,i,j,k,k+1)$ gives the first word. Otherwise if $xk$ is present, then $i<x$. According as $(i-1)x$ is present or absent, use $(i-1,x,j,k,k+1)$ or $(i-1,i,x,j,k,k+1)$, giving the first or third word. The case of an edge $iy$ follows by reflection, since these two patterns are invariant under reversing the vertex order. In the remaining case $(i,x,j,y,k)$ gives the second word.

If $lr$ is present the component is complete. Otherwise let $u$ be the last neighbor of $l$ and let $v+1$ be the first neighbor of $r$, including each vertex itself. If $u+1\le v$, use the cuts from $u+1$ through $v$. In the remaining case $v\le u$, either $v=l$ or $u+1=r$ allows a single cut at that endpoint. Suppose then $l<v\le u<u+1<r$.

* If $v<u$ and $v(u+1)$ is present, $(l,v,u,u+1,r)$ gives the second word. If it is absent and $v+1<u$, the six vertices $(l,v,v+1,u,u+1,r)$ give the fifth. Otherwise $v+1=u$ and $u$ is a cut.
* If $v=u$, an absent edge $(u-1)(u+1)$ or $u(u+2)$ gives a cut at $u$ or $u+1$, respectively. If both edges are present, $l<u-1$ and $u+2<r$. When $(u-1)(u+2)$ is present the six vertices $(l,u-1,u,u+1,u+2,r)$ give the fourth word. When it is absent the first five give the second.

Each single cut chosen here has complete strict sides by the definitions of $u,v$. This proves the connected assertion. All five patterns are connected, so checking components proves the general assertion.

## Clique chains

**Definition II.3 (clique chains).** Write $G=K_{b_1+1}\vee\cdots\vee K_{b_r+1}$ in its natural order, with every $b_i\ge1$. Put $n=1+\sum b_i$, $M=|E(G)|=\sum_i\binom{b_i+1}2$. We use the LLT coloring convention in Michael Kim (2026), where an increasing pair of colors on an edge contributes $q$. Write $a_\lambda=[s_\lambda]f$ and $E_j=a_{(n-j,1^j)}$, $0\le j<n$.

**Theorem II.2 (three blocks).** A three-block clique chain $K_{p+1}\vee K_{b+1}\vee K_{s+1}$, for $p,b,s\ge1$, is ribbon-Schur positive if and only if $b=1$. In the positive direction the middle block is $K_2$. Victor Wang's Theorem 4.3 applies with $m_1=p+1,\ m_2=s+1$, path parameter zero and both deletion counts zero.

**Theorem II.3 (interior blocks).** If $r\ge3$ and **every** interior $b_i\ge2$, the LLT polynomial fails coefficientwise membership in the real ribbon cone. For three cliques $(p,b,s)$, $p,s\ge1$, put $m=1+[p\ge2]+[s\ge2]$. The following negative coefficients suffice.

| Interior | Functional | Power | Value |
|---|---|---|---|
| $b=2$ | $D_2$ | $2$ | $-1$ |
| $b=3$ | $D_{n-3}$ | $M-4$ | $-m$ |
| $b\ge4$ | $D_{n-4}$ | $M-5$ | $-m$ |

In particular this covers *all* odd $b\ge3$, the case that passes the original three-shape test. For $b=1$ the three-clique graph has the usual path between two end cliques, a case of Wang's Theorem 4.3. The converse to the interior-block theorem already fails at four blocks. The weights $(1,2,1,2)$ include an interior 1 and fail by §3 below.

## 1. Dual forms for every order

**Proof of Theorems II.2 and II.3.** The next four sections construct separating forms, evaluate them on chains and identify a negative coefficient. Wang's theorem supplies the positive direction.

**Definition II.4 (dual forms).** Let $H_k(f)=\langle h_{n-k}p_k,f\rangle$, with Hall pairing. For $2\le k<n$ define

```math
 D_k=(-1)^{k-1}(H_k-E_0)
 +\sum_{\substack{1\le j\le k-1\\ j\equiv k-1\bmod 2}} E_j
 +\sum_{\substack{1\le j\le 2k-n-1\\j\equiv k\bmod 2}} E_j . \tag{1}
```

**Lemma II.1.** Each $D_k$ is nonnegative on the ribbon cone.

**Proof of Lemma II.1.** It suffices to test the ribbon generators. The evaluations of $H_k$ in (2) and (3) hold throughout $1\le k\le n$, taking $h_0=1$. For a nonempty cut set $S$ of size $j$, least cut $u$ and greatest cut $v$, one has

```math
 H_k(R_S)=(-1)^{j-1}\big([v-u<k]-[v<k]-[n-u<k]\big). \tag{2}
```

Indeed $\langle h_\lambda,h_{n-k}p_k\rangle$ counts the parts of $\lambda$ of size at least $k$, by the coproduct or the identity $p_k^\perp h_i=h_{i-k}$. In ribbon inclusion-exclusion mark such an interval. An optional cut strictly outside it cancels the term. The surviving intervals have endpoints in $(0,n),(0,v),(u,n),(u,v)$, with inclusion-exclusion signs $+,-,-,+$ after extracting $(-1)^j$. A zero-length interval contributes zero. This proves (2).

The parentheses are $0,1,-1$. A positive value requires $j\le k$, and its contribution in (1) is negative only for $j\equiv k-1$, hence $j\le k-1$. A negative value requires both end conditions, so $j\le v-u+1\le2k-n-1$. It contributes negatively only at $j\equiv k$. The two hook sums compensate all these possibilities since $E_d(R_S)=[j=d]$. For the empty set $H_k=E_0=1$. Each correction is necessary when the corresponding negative pattern is realized. For even $k$ with $2k>n$ no single cut can give a positive parenthesis, so the $E_1$ correction can be omitted. Section 5 computes the exact minima.

For $n\ge4$, $D_2=E_1+E_2-a_{(n-2,2)}$ by Pieri, giving the functional $D$ of Michael Kim (2026), Proposition 2.1. For $n\ge6$,

```math
 D_3=E_2+a_{(n-3,3)}-a_{(n-3,2,1)}+E_3 .
```

At $(n,k)=(6,3)$ this is exactly Michael Kim's $\Psi$. The new use of large $k$, including $k>n/2$, requires keeping the last correction in (1).

## 2. Evaluation from the coloring definition

**Lemma II.2 (coloring sums).** Number vertices from one in the chain calculation. Write $d_v$ for the earlier degree of $v$ and $d_v(S)$ for the number of its earlier neighbors in $S$. The degree list starts with 0 and appends the sequence from 1 through $b_i$ for each block in turn. For any induced subgraph with its inherited order use its own earlier degrees. We use the standard symmetry of unicellular LLTs of natural unit interval graphs, also valid for their induced subgraphs. Then

```math
 \sum_{j=0}^{n-1} E_j z^j=\prod_{v\ne1}(1+zq^{d_v}),\qquad
 H_k=\sum_{|S|=k}q^{\sum_{v\in S}(d_v-d_v(S))}
               \prod_{v\in S\setminus\{\min S\}}(1-q^{d_v(S)}). \tag{3}
```

**Proof of Lemma II.2.** For the first identity, order the vertices by weakly increasing color, with ties in decreasing vertex order. The resulting words contribute fundamental functions with strict positions at ascents of the word. The coefficient at the final $j$ strict positions equals $E_j$ because the associated ribbon is a hook. Such a word decreases to vertex 1 and then increases on a chosen subset of $j$ other vertices. Exactly the edges whose larger endpoint belongs to that subset count as ascents. For the second identity split the alphabet into a lower and an upper part, with the $k$ vertices in $S$ using the upper alphabet. The cross weight is the stated power. Pairing with $h_{n-k}$ gives 1 on the lower part. On the upper part use $p_k=\sum_{j=0}^{k-1}(-1)^j s_{(k-j,1^j)}$ and the first identity.

## 3. Complete classification for the original D

For $n\ge4$, $D_2=H_1-H_2$. The contribution to $H_2$ from a block of $b_i$ new vertices after a joint of earlier degree $a=b_{i-1}$ (take $b_0=0$) is

```math
 q^a(1-q^{b_i})+\sum_{j=2}^{b_i}(q^j-q^{2j-1}).
```

Group the edges by their endpoint in the following way. For the edges from the incoming joint, sum $(1-q)q^{a+j-1}$ over the later endpoint of degree $1\le j\le b_i$, which gives $q^a(1-q^{b_i})$. For two new vertices, fix the later degree $j$ and sum $(1-q)q^{i'+j-1}$ over earlier degrees $1\le i'<j$, which gives $q^j-q^{2j-1}$. Subtracting these contributions from $H_1$ gives

```math
 D_2=\sum_i\sum_{j=1}^{b_i}q^{2j-1}
 +\sum_{i=2}^r q^{b_{i-1}+b_i}-\sum_{i=2}^{r-1}q^{b_i}\qquad (r\ge2). \tag{4}
```

For $r=1$ there are no adjacent or interior terms, and one must add $q^{b_1}$ to the odd sum. The formula without that term requires $r\ge2$. The odd coefficients are nonnegative since every negative odd term is covered inside its own block. The full identity (4), including the odd terms and the single-block adjustment, is already in Kangsu Kim (2026), §2.

Thus for arbitrary $r$ the test passes precisely when one can assign each even interior weight a distinct adjacent pair of that sum. Indeed each weight competes only with weights of the same value, so this is ordinary multiset containment. Equivalently failure occurs if some even $t$ has more internal occurrences than adjacent pairs of smaller weights summing to $t$. For $r=3$ failure is exactly an even interior weight. For $r=4$, write $(p,b,c,s)$. Both odd pass. Both even fail since the smaller cannot be covered. If only $b$ is even, it passes if and only if $b=c+s$. If only $c$ is even, it passes if and only if $c=p+b$. No chain of one or two blocks fails this test.

With no interior 1, an interior 2 always fails at $t=2$ because every adjacent pair contains an interior weight, and hence its sum is at least three. It remains to treat the case where every interior weight is at least 3.

## 4. High coefficients and a uniform obstruction

Let $`\ell=n-k\in\{3,4\}`$, $k\ge2$, with $M>\ell+1$. Put $x=q^{-1}$ and introduce a variable $u$ marking omitted vertices. By (3) write

```math
 G(u,x)=\sum_{\substack{S\ne\varnothing\\G[S]\ {\rm connected}}}
 u^{|\bar S|}x^{\sum_{v\in\bar S}(d_v-1)}
 \prod_{v\in S\setminus\{\min S\}}(1-x^{d_v(S)}).
```

Then $`[q^{M-\ell-j}](-1)^{k-1}H_k=[u^\ell x^j]G`$. Disconnected subsets give zero by (3), and on a connected induced clique chain the product is $\prod_i F_{c_i}$, $F_d=\prod_{a=1}^d(1-x^a)$, where $c_i$ is the number of retained vertices of block $i$ minus one, or zero for a missing block. Each joint starts the next block. For $j=0,1$ the only hook term of (1) that can contribute is $E_{k-1}$. All other hook terms of positive index omit at least $\ell+2$ positive degrees, and $E_0=1$ does not contribute because $M>\ell+1$. Its two coefficients are $[u^\ell]B^r$ and $[u^\ell]m u B^r$, respectively, where

```math
 B=1+u,\quad Y=u-1,\quad a=\#\{i:b_i=1\},\quad m=r-a .
```

There is one degree 1 per block and one degree 2 per block of weight at least 2.

Assume $r\ge3$ and all interior weights are at least 3. Let $t$ count the interior weights equal to 3, and $e$ count incidences of an endpoint of weight 1 next to such a 3, with both incidences counted in $(1,3,1)$. The following truncation suppresses terms of exponent at least two.

```math
 G=(1+u/x)\big(B(1+Yx-x^2)\big)^m(B-x)^a
        -t u^2 B^r x+e u^3 B^{r-1}x+O(x^2). \tag{5}
```

**Verification of the truncation.** Only the initial vertex has negative excess $d_v-1=-1$. Apart from that vertex only omissions of degrees 1, 2, 3 can matter, with total excess at most 2. Until an endpoint joint is omitted, the following independent block factors count all choices, including the factors $F_{c_i}$.

* For the final block of weight $b$, omit a subset $J\subseteq[1,b]$, with term $u^{|J|}x^{\sum_{d\in J}(d-1)} F_{b-|J|}$. Through exponent 2 the sum is $Z_b=B(1+Yx-x^2)$ if $b\ge2$, and $Z_1=B-x$. Indeed the only $J$'s needed are $`\varnothing,\{1\},\{2\},\{1,2\},\{3\},\{1,3\}`$ when present. For an interior block the outgoing joint must be retained, so exclude $b$ from $J$. This subtracts $u B x^2$ at $b=3$. Multiplication by the root term $u/x$ and constant terms of the other factors gives the term with $t$.
* For the first block of weight $p$, with outgoing joint retained, use $J\subseteq[1,p-1]$, with the same term as above when the first vertex stays, and replace $F_{p-|J|}$ by $(u/x)F_{p-1-|J|}$ when it is omitted. For $p\ge4$ the sum is $(1+u/x)Z_p$ through exponent 1, by the same six choices. For $p=3$ only $`\varnothing,\{1\},\{2\},\{1,2\}`$ are allowed. With the shorter factors $F_2,F_1,F_1,F_0$ they again give $B(1+Yx-x^2)$ through exponent 2 when the first vertex is omitted, before the factor $u/x$. At $p=2$ the sum is $B(1-x)+(u/x)(B-x)$ to that precision. At $p=1$ it is $1-x+u/x$.
* Omitting the first joint requires omitting the entire first block on this side, unless no later vertices survive. The latter would omit the next interior block of weight at least 3, costing excess at least 3 before the initial vertex saving. Similarly, a missing last joint requires the entire last block to be absent. No deeper joint can be omitted since one side would include an entire interior block of new vertices of excess at least 3. These bounds concern connected, nonempty $S$.
* An absent first block can only have $p=1,2$, contributing $u^2/x$ or $u^3$. Its successor loses the starting vertex, so its factor uses $F_{b-1-|J|}$ with $b\notin J$. Through exponent 2 this gives $B(1+Yx-x^2)$ by the six choices for $b\ge4$ and the four just listed for $b=3$. Thus at $p=2$ the change in the successor is too high to matter, and adding $u^3$ to the first factor gives $(1+u/x)Z_2$ through exponent 1. At $p=1$ adding $u^2/x$ gives $(1+u/x)Z_1$. The successor correction at $b=3$ contributes $u^3 B^{r-1}x$.
* An absent last block is affordable only when its weight is 1 and the previous weight 3. Omitting that joint costs excess 2. The first vertex must be omitted, and the last new vertex of weight 1 must also go, giving $u^3 B^{r-1}x$. The other degree-one choices are free, including omission of the first joint when $p=1$. The latter possibility is counted here only, since the preceding cases retained the last joint. Even for $(1,3,1)$ the middle degree-two vertex remains.

This proves (5). In particular the calculation uses no size cutoff.

For $\ell=3,\ j=0$, adding the hook term gives

```math
 [q^{M-3}]D_{n-3}=[u^3]\{2 B^r+u(mY B^r-a B^{r-1})\}
 =-r(r+1)(r-4)/6-a .
```

This is negative for $r\ge5$, and also for $r=4,\ a>0$. For $j=1$, add the hook term to (5) and extract $u^\ell$ from

```math
 mY B^r-a B^{r-1}
 +u\left(\binom m2Y^2B^r-maYB^{r-1}+\binom a2 B^{r-2}\right)
 -t u^2 B^r+e u^3 B^{r-1}.
```

For $r=4,a=0,\ell=4$ this is $-12-6t$. For $r=3,b_2=3,\ell=3$ it is $-m$, using $t=1,e=a$. For $r=3,b_2\ge4,\ell=4$ it is $-m$, using $t=e=0$. Every chosen $k$ is at least 3, and $M>\ell+1$ since $M\ge8$ when $\ell=3$ and $M\ge12$ when $\ell=4$. This proves the result.

For example $K_2\vee K_4\vee K_2$ gives $[q^4]D_3=-1$ and $K_3\vee K_4\vee K_3$ gives $[q^8]D_5=-3$, the latter at a different coefficient from Michael Kim's degree-eight certificate. The proof leaves room for cancellation on chains with an interior edge block. The full nonnegativity of $D_2$ on such a chain gives only the multiset criterion of §3.

## 5. Optimal hook corrections to arbitrary combinations

Put $A_k=(-1)^{k-1}H_k$. Take any real weights $c_2,\ldots,c_{n-1}$. For each $j$ form the finite set $P_j$ of vectors

```math
 z_k=(-1)^{k+j}\big([n-u-w<k]-[n-u<k]-[n-w<k]\big),\quad 2\le k<n.
```

Here $u,w\ge1$ range over the two margins, with $u+w=n$ for $j=1$, and $u+w\le n-j+1$ for $j\ge2$. Use $`P_0=\{((-1)^{k-1})_k\}`$. Then

```math
 \sum_k c_k A_k-\sum_{j=0}^{n-1}\min_{z\in P_j}(c\cdot z)\ E_j \ \ge\ 0 \tag{6}
```

on the ribbon cone. For fixed $c$ every displayed hook correction is individually minimal. Indeed (2) gives these exact vectors, and each allowed pair of margins occurs since there is room for the other $j-2$ cuts strictly between the first and last. A ribbon with $j$ cuts has exactly the one hook coordinate $E_j=1$.

For example, all the individual tests (1) pass on $b=(1,1,1,3,1,2,1)$ of size 11, but $c_4=c_8=-1$, all other $c_k=0$, gives

```math
 [q^6](H_4+H_8-2E_0+E_2+E_4+E_6+E_8)=12-77+0+0+56+7+0=-2 .
```

The exact minima of $c\cdot z$ at $j=0,\ldots,10$ are $(2,0,-1,0,-1,0,-1,0,-1,0,0)$. Thus two forms together detect a failure that all the individual tests miss. Appendix A.3 gives two independent evaluations.

## 6. Disjoint unions and a derivation

**Definition II.5 (derivation).** Define $U(f)$ by setting every $h_i=1$ for $i\ge1$, and $D(f)$ by taking the formal partial derivative with respect to $h_1$ before that substitution. Thus $U$ evaluates at the single letter 1 and $D(h_\alpha)$ counts parts equal to one. For $n\ge4$ we have $D=D_2$, since on $h_\alpha$ the difference $H_1-H_2$ counts those parts. In smaller degrees we retain the derivative definition. For $n\ge4$ the nonnegativity of $D$ is Michael Kim (2026), Proposition 2.1. The cases $n=4,5$ are already in BTvW §6.1. Here is another proof. On a ribbon, marking a part of size one forces all its incident cuts to remain. Any optional cut cancels in inclusion-exclusion, leaving only positive contributions. Therefore $D\ge0$ on the ribbon cone. The product rule gives

```math
 D(fg)=U(f)D(g)+D(f)U(g),\qquad D(h_1^u f)=D(f)+uU(f).
```

As $U(L_G)=1$, the polynomial $D(L_G)$ is additive under disjoint union. Isolated vertices cannot change a positive-degree deficit. Formula (3) at orders one and two gives the edge expression

```math
 D(L_G)=\sum_j q^{d_j}+(q-1)\sum_{i<j,\ ij\in E} q^{d_i+d_j-1}.
```

For the single vertex this follows directly. For two or three vertices the same marked-part argument uses $H_1-H_2$ with $H_n=\langle p_n,-\rangle$ when needed. The edge expression and (4) for at least two blocks agree with K. Kim (2026), §2. In particular

```math
 C_1=1,\qquad C_r=D(L_{K_r})=q^{r-1}+\sum_{j=1}^{r-1}q^{2j-1}\quad(r\ge2).
```

Adding a final vertex of earlier degree $b=r-1$ changes the value by $q^b-q^{b-1}+q^{2b-1}$. This proves the formula by induction. In particular $[q^{2j}]C_r=[r=2j+1]$ for $j\ge1$, and $D(L_{P_3})=2q+q^2$. For a single triangle the extra $q^2$ matters.

### 6.1 Small components

Let $X,Y$ be the area words $12110,22210$, respectively, and

```math
 H=uP_1\sqcup vK_2\sqcup wP_3\sqcup zK_3 .
```

Here $P_1$ is an isolated vertex. Multiplicities are nonnegative integers. These are all possibilities for components of at most three vertices.

**Theorem II.4 (small components).** The following statements hold.

1. $X\sqcup H$ passes exactly when $w+z\ge1$ and $u+v+w+z\ge2$.
2. $yY\sqcup H$ passes exactly when $z\ge y$.
3. If $u+v\ge x$, then $xX\sqcup H$ passes exactly when $w+z\ge x$.
4. A sufficient condition for $xX\sqcup yY\sqcup H$ to pass is $z\ge y,\ w+z-y\ge x,\ u+v+w+z-y\ge2x$.

**Proof of Theorem II.4.** Direct substitution gives $[q^2]D(L_X)=[q^3]D(L_Y)=-1$. The contributions of $H$ to these coefficients are $w+z$ and $z$. This proves the necessary lower bounds. For the two exceptional single additions $X\sqcup P_3$ and $X\sqcup K_3$, the respective functionals in the certificate data have minimum zero on the 128 ribbons and value $-1$ at the coefficient of $q^2$.

For sufficiency we need just two kinds of positive expansions. A copy of $Y$ together with a triangle passes. A copy of $X$ together with any three-vertex component and one further component of size at most three also passes. Appendix A.3 gives the exact identities used here.

First give one triangle to each copy of $Y$. Give each $X$ a remaining three-vertex component and one other unused component. The three bounds in item 4 allow precisely this allocation. The product rule for ribbons proves sufficiency in all four statements, since the unused components pass by Wang's theorem.

The minimum number of added vertices for $X$ is four, attained by a singleton with either three-vertex graph. If only singletons and copies of a single $K_r$ are allowed, $r=3$ is necessary, and the first criterion then applies. The union of two failing graphs can also pass. Take $X\sqcup K_3$ and $Y\sqcup P_3\sqcup P_1$, then regroup the components as $(X\sqcup P_3\sqcup P_1)\sqcup(Y\sqcup K_3)$.

### 6.2 Persistent deficits

**Theorem II.5 (persistent deficits).** For every $t\ge1$, let $G_t$ be the chain with weights $1,2,6,10,\ldots,4t-2,1$, where the middle list is $(4j-2)_{j=1}^t$. This connected graph has $2t^2+3$ vertices. If an added disjoint union of cliques makes it pass, then each size $4j-1$, $1\le j\le t$, must occur.

**Proof of Theorem II.5.** Indeed (4) applies because the chain has at least two blocks. Sums of consecutive interior weights are divisible by four, and those involving the ends are odd. For $r\ge2$ blocks with $b_i\ge1$ and every even $s>0$, (4) gives the number of adjacent sums equal to $s$ minus the number of interior weights equal to $s$. Each coefficient at $q^{4j-2}$ is therefore $-1$. Only a clique of size $4j-1$ can supply it. In particular no choice of $t-1$ nontrivial sizes, with arbitrary multiplicities and isolated vertices, suffices. For the smaller example with weights $(1,2,4,1)$, the two deficits at 2 and 4 also exclude every single choice of size. This argument leaves open what unrestricted sizes can do for a fixed graph.

For $P_a\vee K_m\vee P_b$, where $P_i$ is the path on $i$ vertices and $a,b\ge2$, odd $m\ge5$ gives coefficient $-1$ at $q^{m-1}$ in (4). The only possible neighboring sums are 2 and $m$. The case of three cliques with an odd middle size is K. Kim (2026), Theorem 2. Here we apply the same block formula to path tails. At $m=3$ that test may be inconclusive.

## 7. A triangle between paths

Put $A_j=L_{P_j}$ and $n=a+b+1$. Numbering vertices from one, $P_a\vee K_3\vee P_b$ adds the edge $(a,a+2)$ to $P_n$. Its LLT function satisfies

```math
 L=(1+q)A_n+qh_1A_{n-1}-q(A_aA_{n-a}+A_{a+1}A_{n-a-1}). \tag{7}
```

On an arbitrary finite alphabet take $`\mathbf{T}_{ij}=x_j q^{[i<j]}`$, $`\mathbf{J}_{ij}=x_j`$, $`\mathbf{U}_{ij}=x_j[i<j]`$ as transition matrices, so $`\mathbf{T}=\mathbf{J}+(q-1)\mathbf{U}`$ and $`\mathbf{J}^2=h_1\mathbf{J}`$. The shortcut replaces $`\mathbf{T}^2`$ by $`\mathbf{B}_{ij}=q^{[i<j]}(\mathbf{T}^2)_{ij}`$. For $`i<j`$ the sum of the letters above $`i`$ plus those below $`j`$ is $`h_1+\sum_{i<h<j}x_h`$. For $`i\ge j`$ the change is zero. Hence

```math
 \begin{aligned}
 \mathbf{B}-\mathbf{T}^2&=q(q-1)h_1\mathbf{U}+q(q-1)^2\mathbf{U}^2,\\
 \mathbf{B}&=(1+q)\mathbf{T}^2+qh_1\mathbf{T}-q(\mathbf{T}\mathbf{J}+\mathbf{J}\mathbf{T}).
 \end{aligned}
```

Attach the two remaining paths. A transition $\mathbf{J}$ removes the interaction at that boundary, giving (7).

Classifying color words by their strict rises gives $A_n=\sum_S q^{|S|}R_S$. For $A_jA_{n-j}$ the boundary $j$ is ignored in the exponent. With $s_i=[i\in S]$, (7) becomes

```math
 L=\sum_{S\subseteq[n-1]}q^{|S|}\big(1+(1-q)(s_1-s_a-s_{a+1})\big)R_S . \tag{8}
```

Although this is signed, it restricts nonnegative expansions of $[q^k]L$ to $|S|=k-1,k$, by the hook coefficients. Summing inclusion-exclusion also gives

```math
 A_n=\sum_{\alpha\models n}q^{\ell(\alpha)-1}(1-q)^{n-\ell(\alpha)}h_\alpha . \tag{9}
```

**Theorem II.6 (path tails).** For every $k\ge2$, the coefficient of $q^k$ for $P_2\vee K_3\vee P_{2k-2}$ lies outside the ribbon cone. For equal tails $a=b\ge2$, the coefficient of $q^2$ always lies outside it.

**Proof of Theorem II.6.** In the first case $n=2k+1$. Set $\lambda=(3,2^{k-1})$. On the two allowed lengths $k,k+1$ we have

```math
 [h_\lambda]R_S\le [s_{(k+2,k-1)}]R_S . \tag{10}
```

At length $k+1$ the left side is minus the number of ways to merge once to obtain the specified parts. At length $k$ it is one only for an ordering of $\lambda$, which has no consecutive cuts, and zero otherwise. In a tableau of this two-row shape with $k-1$ descents, the lower row must consist of $S+1$. When the cuts are nonconsecutive this gives a unique valid tableau, since every lower entry is preceded by an upper entry. A tableau with $k-1$ entries below the first row has at most $k-1$ descents, so a ribbon with $k$ cuts contributes zero here.

In (7) and (9) terms involving $h_1$ drop out at $\lambda$. The $k$ orders have first part 2 in $k-1$ cases and first part 3 in one. Thus

```math
 [h_\lambda]L=q^{k-1}(1-q)^{k+1}\{k(1+q)-(k-1)-1\}=kq^k(1-q)^{k+1}.
```

By (8) the two-row coefficient at $q^k$ sums $s_2+s_3-s_1$ over nonconsecutive choices of $k-1$ cuts among $2k$ positions. Prefixes 010 and 100 cancel with fixed remainder, 101 and 000 contribute zero, and only 001 survives. Its fourth bit must be zero. The remaining $2k-4$ positions give $\binom{k-1}{k-2}=k-1$ choices, including the empty remainder for $k=2$. Inequality (10) would give $k\le k-1$, a contradiction even for nonnegative real coefficients.

For equal tails, $n=2a+1$. Equations (7) and (9) give $[h_{(a+1,a)}]L=2q^2(1-q)^{n-2}$. At $q^2$ only lengths two and three are possible. The complete coefficient is at most one at length two and nonpositive at length three. But the total weight at length two is the hook coefficient $1+1-1=1$ by (8). It cannot produce two.

### 7.1 Overlapping cliques

**Proposition II.1 (overlapping cliques).** Return to vertex indices starting at zero. Let $B_m$ have area word $(2,2,m-1,m-2,\ldots,1,0)$, for $m\ge3$. It passes exactly for $m=5$.

**Proof of Proposition II.1.** The certificates in Appendix A.3 give failure at three and four and success at five. Substituting $e=(2,3,m+1,\ldots,m+1)$ in the edge expression gives

```math
 D(L_{B_m})=C_m+2q^2-q^3+q^4-q^{m-1}-q^m+2q^{m+1}.
```

Indeed the clique's initial degrees 0 and 1 become 2 and 2, and the two outside vertices add the edges $01,02,12,13$. For even $m\ge6$ the coefficient at $q^m$ is $-1$.

For odd $m\ge7$, set $V=m-1=2d-2$, $d\ge4$, $n=m+2$, $T(V,j)=jV-\binom j2$, $t=T(V,d-1)+1$, and $\bar q=q^{-1}$. Since $n\ge2d$, the last correction in (1) vanishes. The earlier degrees are $0,1,2,2,2,3,\ldots,V$. All relevant hooks have top degree below $t$. By (3) the remaining expression is

```math
 \sum_{|S|=d} q^{\sum_{i\in S}d_i}
 \prod_{i\in S\setminus\{\min S\}}(1-{\bar q}^{d_i(S)}).
```

The last $V-1$ vertices form a clique $Q$ with degrees $2,\ldots,V$. With at least two vertices outside $Q$ the highest exponent is at most $T(V,d-2)+4<t$. With exactly one outside, the four candidates have degrees $0,1,2,2$. Here $n=2d+1$. At vertex 0 the maximum exponent is $t-1$. At vertex 1 of earlier degree one the exponent reaches exactly $t$, but this vertex has no neighbor in $Q$. The first selected vertex of $Q$ therefore has $d_i(S)=0$ and gives a zero factor $1-{\bar q}^0=0$. Each degree-two choice makes a clique with $Q$. For each such choice the largest degree is $t+1$, and the unique choice one degree below it cancels the coefficient $-1$ of $\bar q$ in $\prod_{j=1}^{d-1}(1-{\bar q}^j)$.

Choosing entirely in $Q$ gives, by the Gaussian binomial formula for selecting $d$ consecutive-range degrees and multiplying by the clique factors,

```math
 q^{T(V,d)}\frac{\prod_{i=V-d}^{V-1}(1-{\bar q}^i)}{1-{\bar q}^d}.
```

The coefficient of ${\bar q}^{V-d}={\bar q}^{d-2}$ is $-1$, proving the asserted failure. Reversing both the graph order and the color alphabet gives the same conclusions by symmetry.

# Appendix. Formal proofs and finite certificates

## A.1 What the kernel checks

The general development uses Lean 4.37.1 and its initial library. The 45 modules of `RibbonSchur` contain 868 named theorems. In partition coordinates over any ordered field, `conjecture61` proves the facet correspondence, irredundancy by class and convex rigidity, together with the ribbon representation statement. We define the complete coordinates to be dual to the monomial coordinates (`complete := mono`). Consequently `dual_basis` holds by definition. The theorem `pair_perfect` proves nondegeneracy. The identification of this coordinate space with the classical symmetric functions $\Lambda_n$, including the tableau interpretation of the fundamental coefficients, is a mathematical identification outside the kernel.

The 14 modules of `RibbonSharp` add 200 named theorems. The upper proof follows the same divisor descent as Part I, §6.1. The theorem `sharp_convex` gives the short convex test over every ordered field. The lower construction is checked by `unit_count` and `unit_difference`. Theorems `separation_depth` and `exposure_depth` apply from degrees five and three respectively. The formal function uses three in degrees three and four. In our notation this is the exposure depth. The results `separation_three` and `separation_four` give separation at two. Degrees one and two also have direct rational checks. The prime-count reformulation is proved in the text.

The verifier rebuilds both trees twice, checks all 59 object digests against the reference list, prints the axioms of all 1,068 named theorems and checks the dependency closure. The exported proofs are replayed with `leanchecker` and `nanoda` with no permitted axioms. The separate collection from version 1.0.0 retains nine modules with 992 named theorems. These include 19 for forbidden patterns, 12 for residual and deficit arithmetic, 8 for hook and coefficient inequalities, 2 for a mixed chain, 16 for cuts and transport, and 935 separator rows. The graph positivity arguments combining these facts with Wang's theorem and the finite data are given in Part II.

As independent arithmetic checks the four prescriptions agree for $5\le n\le3000$. The sum of $B(n)$ from five through 400 is 1,695. In degrees at most 200 there are 880 admissible chains, with signed differences summing to $-162$. The rational hull check covers degrees one through eight. None of these finite ranges enters the general proof.

## A.2 Interface to the integer certificates

**Cut rigidity.** The cut rigidity module uses slightly stronger direct tests for Part I, §1. For a positive pair $u,v$ of the target, write $x,y,z,w$ for the **bit pairs** of a sample at $u,v,u+v,v-u$. Write $c_x$ for the size of a pair, $T=T(u,v,-u-v)$, $T'=T(u,-v,v-u)$. At a triangle containing 0 extend $T(a,-a,0)=C_a$, by idempotence, so the $u=v$ case needs no new statistic. For each possible nonpositive state of the **target** at $u+v$, the corresponding inequality on the sample is

| State | Inequality |
|---|---|
| negative singleton | $c_x+c_y+c_z\le 3T+3$ |
| empty | $5(c_x+c_y)+T'\le15T+11+c_w$ |
| double | $20(c_x+c_y)+T'+30c_z\le15T+71+c_w$ |

All are tight at the target, and equality forces $c_x=1$. This is a table on $4^4$ local states. For the first line use the zero-triangle observation and $c_x+c_y+c_z\le6$ (when $T=1$ the sum cannot be 6). For the second, if $B(u,v)\ne0$ use $T\ge1$, $T'\le6$ and $c_x+c_y\le4$. The only possible limiting value 26 on both sides would require both pairs double, which gives $T\ge2$. If $B=0$ use the two-pair analysis in Part I, §1 when the sum is 2, and the trivial bound $T'\le 6$ when the sum is smaller (a size sum at most one excludes $T'=6$). For the third, replacing the sample's $z$ by a double increases $T$ by at most $2(2-c_z)$. Apply the second inequality with the third pair empty, and use $T$ at a double equals $B(u,v)+c_x+c_y$. These tests can replace the first part of the separating algorithm. The module `CutRigidity` proves the table and the cyclic propagation for a list of samples satisfying the indicated balance identities. A positive rational combination can be converted to such a list by repeating terms. The real case uses the direct support argument in Part I, §1.

**Finite Farkas matrices.** In each TSV the first field has bit $i-1$ set for a cut at $i$, the second is the minimum integral $\ell^1$ cost *within the fiber of the same sorted original parts*, and the third is a hook correction $H$. The remaining fields $d_\lambda$ follow the column headers. For a representative $a$ and any word $b$ the exact certificate value is

```math
 (-1)^{|S_a|+|S_b|}\sum_\lambda d_\lambda v_b(\lambda)+H[|S_a|\ne|S_b|].
```

This is a pairing as in Part I, §5. Within a fiber, increasing $\ell^1$ search adds signed unit coordinates on the difference vectors $v_b-v_a$. Replacing a dominated column by a dominating one cannot lower any competitor's score. A penalty on the top coordinate then separates the other fibers at that length. Finally the constant and the hook correction enforce zero on the chosen class and strict positivity elsewhere. The minimum claim concerns only the first stage. The verifier drops coordinates constant on the fiber, checks the cost of the remaining coefficients, and exhausts all lower costs, which are at most two.

For each degree the generator packs the coarsening columns by parity into base $2^{18}$ integers. The magnitude bound $H+2^{n-1}\max|d_\lambda|<2^{17}$ is checked for every row. Thus if any signed value were negative, its first negative digit from below would give a residue at least half-base. A negative packed total truncated to zero by natural subtraction would fail the tests at every other index. The Lean checker requires exactly the target digit zero, every other digit strictly between zero and half-base, and no remaining digits. The creation of the input columns from actual cut sets and the transfer from the packed arithmetic to the symmetric-function statement are external to Lean. The verifier generates the columns by a Boolean zeta transform, compares the formal inputs and row formulas, and checks every signed pairing directly on all compositions.

In `valid` with parameters $N,i,a$, the zero digit is $N-1-i$, with the least significant digit numbered zero. The representative is the least numerical mask in each class. In the following table the third column counts the arithmetic tests in the formal rows. The last column includes repeated coarsening vectors.

| Degree and classes | Compositions | Representative pairs | All pairings |
|---|---|---|---|
| 9 with 135 classes | 256 | 18,225 | 34,560 |
| 10 with 272 classes | 512 | 73,984 | 139,264 |
| 11 with 528 classes | 1,024 | 278,784 | 540,672 |
| Total of 935 classes | 1,792 | 370,993 | 714,496 |

## A.3 Graph certificates

The formal predicate `Unions`, meaning that every component is a Wang graph, is equivalent to being a disjoint union of Wang graphs, including the degenerate presentations described above. In the formalization the nondecreasing endpoint map extends by identity past the finite order. The theorems `connected` and `classification` formalize the two assertions. The link with Wang's positivity theorem is mathematical.


Each area word in `data/explicit.json` has either one expansion for each exponent, or a failing exponent and a Schur coordinate functional. Partitions use decreasing lexicographic order. A mask has bit $i-1$ for the cut at $i$. The positive format records a denominator followed by mask and numerator pairs. Every denominator is one. The list certifies 31 passing graphs with 336 expansions and 40 failing graphs. It includes every $P_a\vee K_m\vee P_b$ with $2\le a\le b,\ m\ge3,\ a+b+m-2\le10$. Of these 34 graphs exactly the triples

```math
 (a,m,b)=(2,3,5),(3,3,5),(2,3,7),(3,3,6),(2,4,6)
```

pass. A path here can have multiple edge blocks. This list is distinct from the classification of three cliques.

For each partition $\mu$ fix the color multiplicities in that order. To compute the monomial coefficient, choose the subset $S$ receiving the last color, $|S|=\mu_{\ell(\mu)}$, and recurse on the remaining induced graph. The shift is the number of increasing edges from its complement to $S$. With one color the answer is one. Base $2^{32}$ stores these polynomials without carries since each coefficient is bounded by $11!$. The Kostka matrix is computed independently by removing the horizontal strip of the largest letter, then inverted by triangular subtraction. For ribbons we expand complete products with the same matrix and apply Boolean inclusion-exclusion. For a positive certificate we compare every Schur coordinate. For a negative certificate we evaluate every ribbon and require a strictly negative value on the specified coefficient.

**Small components (Theorem II.4).** The finite identities needed for sufficiency are nonnegative integral ribbon expansions in `data/EXPANSIONS.md`, each an identity of integers checked by `verify.py` against `data/explicit.json`. In item 1 of Theorem II.4 at least one component must have three vertices, and more than one may do so. Each row lists the area words in the accompanying data, where exchanging disjoint components has no effect.

| Group of components | Words certifying every coefficient |
|---|---|
| $X,K_3$ and one more | 121102100, 1211021010, 12110210110, 12110210210 |
| $X,P_3$ and one more | 121101100, 1211011010, 12110110110, 12110210110 |
| $Y,K_3$ | 22210210 |

**Mixed chain (Part II, §5).** The combined test at degree eleven gives $-2$. The verifier evaluates it by subset recursion and independently by color classes. The signed digit and the 1,024 cut-set inequalities are certified in `src/RibbonSchur/MixedChainWitness.lean`.

The verifier uses integers at $q=2^{3n+10}$ for equation (3) of Part II, with balanced digit decoding. A connected subset starts at a vertex with contribution $q^{d_v}$. Adding a vertex with $h$ earlier selected neighbors in its block contributes $q^{d_v}-q^{d_v-h}$ to the product for $A_k$. On entering a new block only partial subsets ending at the joint can extend. Each coefficient has magnitude below $2^{2n}$ by counting subsets and product choices, so the signed digits also suffice after the hook corrections, which change any coefficient by at most $2^{n-1}+1$. In the worked example $n=11$, adding a guard of $2^{23}$ in every base-$`2^{24}`$ digit through degree 14 prevents borrows. Indeed the two subset sizes together use fewer than $2^{11}$ subsets and at most $2^7$ terms each, and the hooks contribute at most $2^{10}+2$. The digit at degree 6 falls short of its guard by exactly 2.

For chain diagnostics, subset recursion evaluates equation (3) of Part II with a balanced integer radix. The verifier also compares equation (2) of Part II with ribbon inclusion-exclusion in degrees 3 through 12, tests equation (4) of Part II for 32,764 chains in degrees 4 through 16 and checks the stated obstructions on the 2,462 chains in that range having at least three blocks and all interior weights at least two. For the mixed example it additionally computes the Schur vector by colors and converts back to the complete basis. These checks illustrate the arbitrary-degree proofs.

The formal arithmetic for Theorem II.6 bounds the contribution of words with one part three and the rest twos, counts independent choices of positions, and rules out nonnegative integral sums with an arbitrary positive common denominator given the two coefficient identities. The real-cone argument follows from linearity and equation (10) of Part II. Similarly, addition of deficits is formalized after the edge and clique formulas have been derived.

**Open questions.** Does $P_2\vee K_3\vee P_b$ pass for every odd $b\ge9$? Can the hook and power-sum tests be extended to decide membership on all clique chains with interior edge blocks? The joint test in equation (6) of Part II shows that treating the individual orders separately loses information.

## Acknowledgments

I thank Johnny Shields for explaining how the ratio restrictions apply directly to exposure, for drawing my attention to the midpoint in degrees three and four, and for permission to describe the communication of 29 December 2026. That observation prompted the distinction between the two depths throughout this paper.

# References

* L. J. Billera, H. Thomas and S. van Willigenburg. Decomposable compositions, symmetric quasisymmetric functions and equality of ribbon Schur functions. Advances in Mathematics 204 (2006), 204–240. [DOI 10.1016/j.aim.2005.05.014](https://doi.org/10.1016/j.aim.2005.05.014). Numbering follows [arXiv math/0405434v3](https://arxiv.org/pdf/math/0405434v3).
* P. R. W. McNamara. Necessary conditions for Schur-positivity. Journal of Algebraic Combinatorics 28 (2008), 495–507. [DOI 10.1007/s10801-007-0114-z](https://doi.org/10.1007/s10801-007-0114-z).
* Y.-H. Kiem and D. Lee. Geometry of the twin manifolds of regular semisimple Hessenberg varieties and unicellular LLT polynomials. Algebraic Combinatorics 7 (2024), 861–885. [DOI 10.5802/alco.349](https://doi.org/10.5802/alco.349).
* [S] J. Shields. Short coarsenings determine ribbon Schur equivalence. Version 1, 25 October 2026. Zenodo. [DOI 10.5281/zenodo.23644544](https://doi.org/10.5281/zenodo.23644544).
* J. Shields. Alternative approaches to ribbon Schur equivalence, Zenodo (2026). [A common-factor proof of ribbon Schur equivalence](https://doi.org/10.5281/zenodo.24838091), [A Fourier proof of ribbon Schur equivalence](https://doi.org/10.5281/zenodo.25154740), [A proof of ribbon Schur equivalence by mixed derivatives](https://doi.org/10.5281/zenodo.25154711) and [Ribbon Schur equivalence by operator descent](https://doi.org/10.5281/zenodo.25337258).
* S. C. C. Sun and Y. Zhao. Schur-maximal connected skew shapes and two-sided descent classes (2026). [arXiv 2612.35064](https://arxiv.org/abs/2612.35064).
* V. Wang. Expanding the unicellular LLT polynomials of two-headed melting lollipops into ribbon Schurs (2025). [arXiv 2504.08187](https://arxiv.org/abs/2504.08187), Definitions 3.1 and 4.1, Theorem 4.3.
* M. Kim. Obstructions to Ribbon-Schur Positivity for Clique-Chain LLT Polynomials (2026). [arXiv 2612.40046v1](https://arxiv.org/abs/2612.40046v1), Proposition 2.1, Theorems 3.2 and 5.2, and Sections 4.1 and 4.2.
* K. Kim. Ribbon Schur positivity of unicellular LLT polynomials through degree eight. Version 1.0.0 (2026). [Zenodo 10.5281/zenodo.25680273](https://doi.org/10.5281/zenodo.25680273), [concept DOI 10.5281/zenodo.25680272](https://doi.org/10.5281/zenodo.25680272). [Source and manuscript](https://github.com/karma012382/llt-ribbon-schur-cone-v1/blob/v1.0.0/MANUSCRIPT.md).

## AI-Assistance Disclosure

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.
