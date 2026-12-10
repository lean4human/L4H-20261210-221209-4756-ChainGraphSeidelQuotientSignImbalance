# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Positive and negative Seidel quotient eigenvalues of chain graphs

## Original statement

    Does there exist a connected chain graph $G$ for which the quotient $Q_S$ of its Seidel matrix with respect to the binary run partition has different numbers of strictly positive and strictly negative eigenvalues, counted with algebraic multiplicity?

## Source or original work

    Santanu Mandal, Ranjit Mehatari, and Kinkar Chandra Das. On the spectrum and energy of Seidel matrix for chain graphs. arXiv:2205.00310v1 (2022). Problem 2.5, page 7, Section 2.1. The connected chain graph and Seidel matrix are defined on page 2. The run partition and its quotient matrix are given on pages 4–5.

## Definitions and assumptions

    A connected chain graph is encoded by $0^{s_1}1^{t_1}\cdots 0^{s_k}1^{t_k}$, where $k\ge 1$ and $s_i,t_i$ are positive integers for $1\le i\le k$. Its order is $n=\sum_{i=1}^k(s_i+t_i)$. A vertex in the zero run $Z_i$ is adjacent to a vertex in the one run $O_j$ exactly when $i\le j$. There are no edges between vertices in runs of the same symbol.
    
    Let $S=J-I-2A$, where $J$ is the all-ones matrix, $I$ is the identity, and $A$ is the adjacency matrix of $G$. The equitable partition consists of the $2k$ runs. In the quotient $Q_S$, an entry in row $R$ and column $C$ is the sum of entries of $S$ in the columns belonging to $C$, taken in the row of any vertex of $R$. For $1\le i,j\le k$, the entries are given by
    
    $$
    (Q_S)_{Z_i,Z_j}=s_j-\delta_{ij},\qquad
    (Q_S)_{O_i,O_j}=t_j-\delta_{ij}.
    $$
    
    $$
    (Q_S)_{Z_i,O_j}=\varepsilon_{ij}t_j,\qquad
    (Q_S)_{O_i,Z_j}=\varepsilon_{ji}s_j,\qquad
    \varepsilon_{ij}=\begin{cases}
    -1 & \text{if } i\le j,\\
    1 & \text{if } i>j.
    \end{cases}
    $$
    
    Here $\delta_{ij}$ is the Kronecker delta. With $D=\operatorname{diag}(s_1,t_1,\ldots,s_k,t_k)$ in interleaved run order, $D^{1/2}Q_SD^{-1/2}$ is real symmetric. Thus the eigenvalues of $Q_S$ are real.
