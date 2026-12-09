# MATH-10534 — Complete Negative Resolution of Remark 4.10 (arXiv:2612.02285)

- **Status:** `SOLVED_PART` (Complete resolution of the named open question in **Remark 4.10 (`rem:quasisimple-simplealg`)** of arXiv:2612.02285; the main Černý Conjecture and other open questions in the paper remain open.)
- **Source Paper:** Emanuele Rodaro and Riccardo Venturi, *"Structure of Possible Minimal Counterexamples to the Černý Conjecture"*, arXiv:2612.02285 (posted December 1, 2026).
- **Resolved Open Problem (Remark 4.10, `src/main.tex` lines 1241–1243):**
  > *"We do not know whether a quasi-simple automaton can have simple algebra; the automata of Example 6.5 do not."*
- **Resolution:** **NO.** No quasi-simple synchronizing automaton can have simple synchronized algebra $R_K(\mathcal{A}) \simeq M_d(K)$ over any field $K$ of characteristic $0$ (in particular over $K = \mathbb{C}$). In fact, we prove a stronger structural theorem: **every non-simple synchronizing automaton with simple synchronized algebra $R_K(\mathcal{A}) \simeq M_d(K)$ possesses two nontrivial congruences $\theta_1, \theta_2$ with trivial intersection $\theta_1 \cap \theta_2 = \Delta_Q$, and therefore has no monolith** (without even assuming strong connectivity).

---

## 1. Inventory & Literature Audit of arXiv:2612.02285

A complete reading of `src/main.tex` (1,713 lines) and a literature audit through December 9, 2026 identified the following open problems posed in arXiv:2612.02285:

| Reference | Statement | Status |
|---|---|---|
| **Černý Conjecture** (Section 1) | Every $n$-state synchronizing automaton has a reset word of length $\le (n-1)^2$. | Open |
| **Remark 4.10 (`rem:quasisimple-simplealg`)** | Whether a quasi-simple automaton can have simple synchronized algebra $R(\mathcal{A})$. | **Completely resolved (NO) here** |
| **Question 6.6 / Section 6** | Whether strongly connected minimal counterexamples to Černý's conjecture can be quasi-simple / further structural classification of minimal counterexamples. | Open |

Because arXiv:2612.02285 was posted on December 1, 2026, no prior resolution of Remark 4.10 exists in the published or preprint literature.

---

## 2. Main Mathematical Results

Let $\mathcal{A} = (Q, \Sigma, \delta)$ be a deterministic finite automaton on $n = \lvert Q \rvert$ states, let $M(\mathcal{A})$ be its transition monoid (acting on the right), and let $K$ be any field of characteristic $0$. On the $(n-1)$-dimensional augmentation subspace $\mathrm{Aug}(Q) = \{v \in K^Q \mid \sum_{q \in Q} v_q = 0\}$, each $f \in M(\mathcal{A})$ acts by a linear operator $M_f$. The **synchronized algebra** $R_K(\mathcal{A}) \subseteq \mathrm{End}(\mathrm{Aug}(Q))$ is the $K$-span of $\{M_f \mid f \in M(\mathcal{A})\}$.

If $R_K(\mathcal{A}) \simeq M_d(K)$ is a simple matrix algebra of degree $d \ge 1$, then the faithful finite-dimensional $R_K(\mathcal{A})$-module $\mathrm{Aug}(Q)$ decomposes as a direct sum of $k \ge 1$ copies of the unique simple $M_d(K)$-module $K^d$. Hence $n - 1 = k d$, and there exists an invertible $U \in \mathrm{GL}_{kd}(K)$ ($V = U^{-1}$) and a map $X : M(\mathcal{A}) \to M_d(K)$ such that
$$U M_f V = I_k \otimes X(f) \quad \forall f \in M(\mathcal{A}), \qquad \mathrm{span} \{X(f) \mid f \in M(\mathcal{A})\} = M_d(K).$$

### Theorem A (`no_monolith_of_non_simple_simple_algebra`)
Let $\mathcal{A}$ be a non-simple DFA on $n = k d + 1$ states ($d, k \ge 1$) with simple synchronized algebra $R_K(\mathcal{A}) \simeq M_d(K)$ over a field $K$ of characteristic $0$. Then $\mathcal{A}$ has **no monolith**: there exist two nontrivial congruences $\theta_1, \theta_2$ of $\mathcal{A}$ such that $\theta_1 \cap \theta_2 = \Delta_Q$.

### Corollary B (`no_quasisimple_with_simple_algebra`)
**No quasi-simple automaton can have simple synchronized algebra $R_K(\mathcal{A}) \simeq M_d(K)$ over any field $K$ of characteristic $0$ (in particular over $\mathbb{C}$).**

### Proposition C (`sharpDFA5_*`, Sharpness & Non-Vacuity Witness)
The theorem is non-vacuous and sharp: there exists a concrete $5$-state, $2$-letter synchronizing non-simple automaton $\mathcal{A}_5$ with $Q = \{0,1,2,3,4\}$, $a = (0,2,1,4,3)$, and $b = (0,0,2,0,4)$ with:
- reset word $b a b$ mapping all states to $0$ ($\lvert M(\mathcal{A}_5) \rvert = 7$),
- simple synchronized algebra $R_K(\mathcal{A}_5) \simeq M_2(K)$ with multiplicity $k = 2$ (and $U = V = I_4$),
- $5$ congruences in total ($3$ proper nontrivial congruences, including $\{0\},\{1,3\},\{2,4\}$ and $\{0,1,2\},\{3\},\{4\}$ and $\{0,3,4\},\{1\},\{2\}$) whose intersection is trivial (no monolith).

---

## 3. Proof Architecture (Completely Elementary, First-Principles)

1. **Multiplicity $k \ge 2$ (`k_ge_two_of_not_simple`):**
   If $k = 1$, then $\{M_f \mid f \in M(\mathcal{A})\}$ spans all of $\mathrm{End}(\mathrm{Aug}(Q))$. For any nontrivial proper congruence $\sigma$ (say $x_0 \neq y_0$ with $x_0 \mathrel{\sigma} y_0$, and $p_0 \not\mathrel{\sigma} q_0$), the indicator functional $\ell(\delta_a - \delta_b) = [\sigma(a, p_0)] - [\sigma(b, p_0)]$ is nonzero yet annihilates $(\delta_{x_0} - \delta_{y_0}) M_f$ for all $f \in M(\mathcal{A})$, contradicting that $\{M_f\}$ spans $\mathrm{End}(\mathrm{Aug}(Q))$. Thus $k \ge 2$.

2. **$0$-Minimal Ideal & Local Group (`exists_zero_minimal_ideal`, `core_spans_all_mat`, `core_idempotent_and_group`):**
   Let $\mathcal{K}$ be a $0$-minimal ideal of $M(\mathcal{A}) / \mathrm{Syn}(\mathcal{A})$. Since $\mathcal{K}$ contains a non-reset element $x_0$ ($X(x_0) \neq 0$), the $K$-span of $\{X(f) \mid f \in \mathcal{K}\}$ is a nonzero two-sided ideal of $M_d(K)$, hence equals $M_d(K)$. In particular $\mathcal{K}^2 \nsubseteq \mathrm{Syn}(\mathcal{A})$, so $\mathcal{K}$ contains a non-reset idempotent $e$ ($e^2 = e$) whose local $\mathcal{H}$-class $G_e = \{g \in e\mathcal{K}e \mid g \text{ non-reset}\}$ is a finite group with identity $e$, and $\{X(g) \mid g \in G_e\}$ spans $X(e)\,M_d(K)\,X(e)$.

3. **Idempotent Diagonalization & Fixed-Point Count (`idempotent_split`, `augMat_trace_idem`):**
   Diagonalize the nonzero idempotent $E_0 = X(e)$: $P E_0 Q = \mathrm{diag}(I_r, 0)$ with $1 \le r \le d$ and $P Q = Q P = I_d$. Comparing traces of $M_e$ and $I_k \otimes E_0$ in characteristic $0$ yields
   $$\lvert \mathrm{Fix}(e) \rvert - 1 = \mathrm{tr}(M_e) = k \cdot \mathrm{tr}(E_0) = k r \implies \lvert \mathrm{Fix}(e) \rvert = k r + 1.$$
   For each $g \in G_e$, the top-left $r \times r$ corner $A(g)$ of $P X(g) Q$ spans all of $M_r(K)$.

4. **Local Rank $r = 1$ (Contradicting $r \ge 2$):**
   Suppose $r \ge 2$.
   - **Case A:** $G_e$ is not transitive on $F = \mathrm{Fix}(e)$. Split $F = O_1 \sqcup O_2$ into a $G_e$-orbit $O_1$ and its nonempty complement $O_2$. The nonzero vector $w = \lvert O_2 \rvert \sum_{q \in O_1} \delta_q - \lvert O_1 \rvert \sum_{q \in O_2} \delta_q \in \mathrm{Aug}(Q)$ is fixed by every $g \in G_e$. Transforming by $W = V (I_k \otimes Q)$ and taking a nonzero block yields a nonzero vector $u \in K^r$ satisfying $u A(g) = u$ for all $g \in G_e$. Since $\{A(g)\}$ spans $M_r(K)$, $u M \in K u$ for all $M \in M_r(K)$, which is impossible for $r \ge 2$.
   - **Case B** ($G_e$ transitive on $F$): Since $\lvert F \rvert = k r + 1 \ge 2$, Burnside's lemma (`exists_derangement_of_transitive`) produces a fixed-point-free element $g \in G_e$ on $F$. The matrix $M_g \in M_{kr}(\mathbb{Z})$ of $g$ on $\mathrm{Aug}(F)$ (in basis $\{\delta_p - \delta_{p_0} \mid p \in F \setminus \{p_0\}\}$) has integer entries, $\mathrm{tr}(M_g) = -1$, and is similar over $K$ to $I_k \otimes A(g)$. Hence $\chi_{A(g)}(t)^k = \chi_{M_g}(t) \in \mathbb{Z}[t]$. By Gauss's lemma for $k$-th roots of monic integer polynomials (`poly_pow_int_imp_int`), $\chi_{A(g)}(t) \in \mathbb{Z}[t]$, so $\mathrm{tr}(A(g)) \in \mathbb{Z}$, forcing $-1 = \mathrm{tr}(M_g) = k \cdot \mathrm{tr}(A(g))$, impossible for $k \ge 2$ (`Mat.no_int_similar_kronId_neg_one`).

5. **Construction of Two Disjoint Nontrivial Congruences:**
   Since $r = 1$ and $k \ge 2$, we have $\lvert F \rvert = k + 1 \ge 3$. Pick three distinct states $p_0, p_1, p_2 \in F$. Under $W = V (I_k \otimes Q)$, the vectors $(\delta_{p_1} - \delta_{p_0}) W$ and $(\delta_{p_2} - \delta_{p_0}) W$ are supported solely on the $k$ coordinates $(b, 0)$ ($b \in \mathrm{Fin} k$), yielding linearly independent vectors $v_1, v_2 \in K^k$. For $\alpha \in \{1, 2\}$, define

$$
x \mathrel{\theta_\alpha} y \iff \exists u \in K^d,\ \forall b \in \mathrm{Fin}\, k,\ \forall j \in \mathrm{Fin}\, d,\ \big((\delta_x - \delta_y) W\big)_{b, j} = v_\alpha(b) u(j).
$$

   Each $\theta_\alpha$ is a congruence of $\mathcal{A}$ since the right-action of $a \in \Sigma$ maps $u \mapsto u (P X(\delta_a) Q)$, is nontrivial ($p_\alpha \mathrel{\theta_\alpha} p_0$ with $p_\alpha \neq p_0$), and $\theta_1 \cap \theta_2 = \Delta_Q$ by linear independence of $v_1, v_2$. Therefore $\mathcal{A}$ has no monolith and is not quasi-simple.

---

## 4. Lean 4 Formalization & Independent Verification

The entire proof—including commutative rings, characteristic $0$ fields, polynomials, Gauss's lemma for $k$-th roots of integer polynomials, Laplace determinants and $\det(AB) = \det(A)\det(B)$, characteristic polynomials, Kronecker products, finite-dimensional linear algebra, idempotent diagonalization, $0$-minimal ideals of finite transformation monoids, Burnside's lemma for transitive group actions, the main theorems, and the $5$-state sharpness witness—is formalized from first principles in a single standalone `Init`-only Lean 4 (`v4.36.0`) file with **zero external imports**.

### Files
- [`NoQuasiSimpleSimpleAlgebra.lean`](./NoQuasiSimpleSimpleAlgebra.lean): **7,152 lines**, zero imports, zero custom axioms, zero banned tokens.
- [`verify_all.py`](./verify_all.py): Portable stdlib-only verification script (static source audit, Lean 4 compilation + `#print axioms` check, and exact rational/congruence-lattice check of `sharpDFA5`).

### Verified Declarations & Axiom Footprints

| Declaration | Axiom Footprint |
|---|---|
| `CernyNoQuasiSimpleSimpleAlg.no_monolith_of_non_simple_simple_algebra` | `[propext, Classical.choice, Quot.sound]` |
| `CernyNoQuasiSimpleSimpleAlg.no_quasisimple_with_simple_algebra` | `[propext, Classical.choice, Quot.sound]` |
| `CernyNoQuasiSimpleSimpleAlg.sharpDFA5_sync` | `[propext, Quot.sound]` |
| `CernyNoQuasiSimpleSimpleAlg.sharpDFA5_not_simple` | `[propext, Quot.sound]` |
| `CernyNoQuasiSimpleSimpleAlg.sharpDFA5_simple_algebra` | `[propext, Classical.choice, Quot.sound]` |
| `CernyNoQuasiSimpleSimpleAlg.sharpDFA5_no_monolith` | `[propext, Classical.choice, Quot.sound]` |

### Verification Command & Output
```text
python verify_all.py
[PASS] Static source audit: 7152 lines, 0 imports, 0 banned tokens.
[PASS] Lean kernel verified CernyNoQuasiSimpleSimpleAlg.no_monolith_of_non_simple_simple_algebra: ['propext', 'Classical.choice', 'Quot.sound']
[PASS] Lean kernel verified CernyNoQuasiSimpleSimpleAlg.no_quasisimple_with_simple_algebra: ['propext', 'Classical.choice', 'Quot.sound']
[PASS] Lean kernel verified CernyNoQuasiSimpleSimpleAlg.sharpDFA5_sync: ['propext', 'Quot.sound']
[PASS] Lean kernel verified CernyNoQuasiSimpleSimpleAlg.sharpDFA5_not_simple: ['propext', 'Quot.sound']
[PASS] Lean kernel verified CernyNoQuasiSimpleSimpleAlg.sharpDFA5_simple_algebra: ['propext', 'Classical.choice', 'Quot.sound']
[PASS] Lean kernel verified CernyNoQuasiSimpleSimpleAlg.sharpDFA5_no_monolith: ['propext', 'Classical.choice', 'Quot.sound']
[PASS] sharpDFA5 verified: |M|=7, reset=bab, dim R_Q(A)=4 (M_2(Q), k=2), |Con(A)|=5, proper nontrivial=3, no monolith.
ALL VERIFICATIONS PASSED.
```
