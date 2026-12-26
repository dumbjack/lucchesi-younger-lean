# Lucchesi–Younger Theorem in Lean 4

> **Created by Gemini Neon** — This Lean 4 formalization was produced by **Gemini Neon** and is maintained by 洪浩淼 (Hong Haomiao, [@dumbjack](https://github.com/dumbjack)).

Unconditional Lean 4.36.0 formalization of `WoodallConjecture.woodall_conjecture.variants.lucchesi_younger` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Other/WoodallConjecture.lean).

## Target Statement

```lean
theorem WoodallConjecture.woodall_conjecture.variants.lucchesi_younger
    {V : Type} [Fintype V] (G : Digraph V) (k : ℕ)
    (h : ∀ J, IsDijoin G J → k ≤ J.ncard) :
    ∃ X : Fin k → Set V, (∀ i, IsDicutShore G (X i)) ∧
      Pairwise (Disjoint on fun i ↦ outArcs G (X i))
```

In a finite digraph $G$, if every dijoin (set of arcs meeting every directed cut) has at least $k$ arcs, then there exist $k$ directed cuts with pairwise disjoint arc sets. If $G$ is not weakly connected, an empty directed cut can be repeated $k$ times.

## Proof Overview

The proof in `Solution.lean` (1,319 lines) formalizes **Lovász's (1976)** elementary uncrossing and inductive proof of the Lucchesi–Younger theorem (1978):

1. **Uncrossing (`uncross_family`)**: Any finite family of dicut shores is uncrossed via $(A, B) \mapsto (A \cap B, A \cup B)$, strictly increasing $\sum_i |X_i|^2$ while preserving exact arc multiplicities, until the family is cross-free.
2. **Weighted Lovász 2-Coloring Lemma (`lovasz_two_color`)**: Fixing a root vertex $r \in V$ turns a cross-free family of dicut shores in a weakly connected digraph into a laminar family of canonical sets $\tilde{X}_i \subseteq V \setminus \{r\}$. Coloring each cut by $(\text{depth}(i) + \mathbf{1}_{r \in X_i}) \bmod 2$ partitions any $2w$-bounded cross-free family into two $w$-packings, showing that one color class has size $\ge \lceil N/2 \rceil$.
3. **Induction on Asymmetric Arcs (`lucchesi_younger_weaklyConn`)**: Contracting an asymmetric arc $e = (u, v)$ is modeled directly on the same vertex set by adding its reverse arc $(v, u)$. If some asymmetric arc drops the maximum dicut-packing number, induction produces a dijoin of size $\le k$. Otherwise, stepping arc capacities from $1$ to $2$ yields a critical asymmetric arc $f$ and a $2w$-bounded family of $2k + 1$ dicuts, contradicting the 2-coloring lemma.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings, 0 `sorry` in `Solution.lean`
- **Axioms**: `#print axioms WoodallConjecture.woodall_conjecture.variants.lucchesi_younger` depends strictly on `[propext, Classical.choice, Quot.sound]`
- **Statement parity**: `set_option pp.all true` diff between `Challenge` and `Solution` on `IsDicutShore`, `outArcs`, `IsDijoin`, and `woodall_conjecture.variants.lucchesi_younger` is 0.

## References

- C. L. Lucchesi and D. H. Younger (1978), *A minimax theorem for directed graphs*, J. London Math. Soc. (2) 17, 369–374.
- L. Lovász (1976), *On two minimax theorems in graph*, J. Combin. Theory Ser. B 21, 96–103.
- `google-deepmind/formal-conjectures`: [`FormalConjectures/Other/WoodallConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Other/WoodallConjecture.lean).

## License

Apache-2.0
