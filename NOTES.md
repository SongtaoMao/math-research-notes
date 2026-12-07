# Research notes

## [Greedy Beats Low-Degree Polynomials at Finding Cliques in Random Graphs](Greedy%20Beats%20Low-Degree%20Polynomials%20at%20Finding%20Cliques%20in%20Random%20Graphs/main.pdf)

December 6, 2026

**Abstract.** Greedy finds a clique of size $0.9\log_2 n$ in $G(n,1/2)$ with probability tending to one. Can low-degree polynomials in the edge indicators do the same? In Wein's model [Wei21], with expected squared norm at most a constant times the target size, every polynomial score map of degree $o(\log^2 n)$ succeeds with probability tending to zero. Degree $O(\log^2 n)$ suffices. More generally, for fixed $0<p<1$ and $0<\varepsilon<2$, the degree threshold for finding a clique of growing size $s\le(2-\varepsilon)\log_{1/p}n$ is of order $s^2$. This answers a question from the 2024 AIM workshop. We also obtain a threshold of order $\log n$ for balanced independent sets at a fixed fraction of the online threshold in dense partite hypergraphs.

## [Coloring Is No Easier Than Clique for Low-Degree Refutation](Coloring%20Is%20No%20Easier%20Than%20Clique%20for%20Low-Degree%20Refutation/main.pdf)

December 6, 2026

**Abstract.** A proper $k$-coloring of an $n$-vertex graph gives an independent set of size at least $n/k$. Does knowing that all $k$ color classes are independent make a coloring easier to refute than a single clique of size $n/k$ in the complement? For polynomials in the edge indicators of $G(n,1/2)$, we prove that the two problems have the same threshold exponent. Kothari, Vempala, Wein, and Xu [KVWX23] gave refutations of degree $O(\log n)$ for both problems when $n/k\ge 2.1\sqrt n$. We prove their conjecture by showing that for each fixed $\delta>0$ and $k\ge n^{1/2+\delta}$, no polynomial of degree $o((\log n/\log\log n)^2)$ with mean zero and bounded variance under $G(n,1/2)$ takes value at least one on every $k$-colorable graph. This is the degree lower bound they obtained for refuting a clique of size $n/k$. Conversely, for fixed $0<\gamma<1/2$ and $n^\gamma\le k\le n^{1-\gamma}$, counting independent sets gives a polynomial of degree $\Theta((\log n)^2)$ that is at least one on every $k$-colorable graph and has vanishing second moment under $G(n,1/2)$.
