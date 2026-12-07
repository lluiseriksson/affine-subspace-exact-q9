# Translation Midpoint Spectral Gaps, Companion-Subgroup $\frac{2}{9}$-Closure Rigidity Across All Odd Prime Powers, Planar-Slice and Integrality Non-Line Cliffs, Exact Determination $\lambda^*_q(d, 1) = c_q(d, 0)$ for All Prime Powers $q \ge 9$ (Settling the Last Baer Square and Leaving Only $5$ Open), and Zero-Exception Universal $\Theta(q^{-2})$ Breaking Across All $q \ge 3, d \ge 2$

Official verification and manuscript repository for **AIRR.SCIENCE `ARR-2026-GZN4J52NM3R0Y13F`** by **Lluis Eriksson** (*Independent Researcher, Östersund, Sweden*).

## Main Results

1. **Theorem 1 (Translation Midpoint Spectral Gap & Companion-Subgroup $\frac{2}{9}$-Closure Rigidity Across All Odd Prime Powers $q \ge 3$):**
   A 3-line midpoint injection $\Phi : G_{\mathrm{tr}} \times H_{\mathrm{tr}} \hookrightarrow B$ proves $p_{\mathrm{tr}}(v)(1 - p_{\mathrm{tr}}(v)) \le \mathbf{1}\cdot|B|/|A|^2 \le \eta_0$ for every odd prime power $q \ge 3$. Combining the 2-term Hamming triangle inequality with the reciprocal-dilation companion $s_0' = s_0/(s_0 - 1)$ ($p_{s_0} \equiv p_{s_0'}$) forces $s_0^{-1} W = (s_0')^{-1} W \implies g W = W$, proving $C^*$ is an exact $\mathbb{F}_q$-affine subspace up to $\eta_0 < \frac{2}{9} = 0.2222\ldots$ for **every odd prime power $q \ge 3$** (no anchor needed), lifting global finite-$n$ stability across all odd prime powers $q \ge 5$ to $\eta_0 = \frac{222}{1000}$.
2. **Theorem 2 (Exact Codegree $\kappa = 1$, One-Line Planar Integrality $(j - t)(j - t - 1) \ge 0$, and Case A2 Planar-Slice Cliffs):**
   Tightens Lemma 1 to exact projective codegree $\kappa = 1$, proves the $m$-independent planar tangent bound $t(t - 1) N_1(S) \le k(k - 1) - 2 t(q + 1) k + t(t + 1)(q(q + 1) - N_0)$ ($\forall\, t \in \mathbb{Z}_{\ge 2}$), and bounds the entire $S_0 = \Pi_0 \cap S$ slice of non-planar sets by $N_1(S_0)\cdot \frac{(q - 1)^2 q^{d-2}}{q(q^{d+1} - 1)}$.
3. **Theorem 3 (Free PZ Line-Measure Weighting & Exact Determination for ALL Prime Powers $q \ge 9$ — Settling the Last Baer Square!):**
   Proves $p_{\mathrm{line}} + \sum_{u \ge 1}(1 - u/M(\lambda))^2 \mathbb{P}(E_{\mathrm{hasline}} \cap \{K = q + u\}) \le P_{q, d, \eta_0}(\lambda)$ at zero extra RHS cost. Single-piece 4-parameter concave quadratic duals settle **both $q = 11$ ($1.478\times / 1.413\times$) and $q = 9$ ($1.045\times / 1.021\times$)** across all $d \ge 2$, settling **every prime power $q \ge 9$** ($> 35{,}555\times$ below $320{,}000$, **every Baer square $q \ge 9$ settled**) and leaving **only $5$ prime powers open in all of mathematics**: $\{3, 4, 5, 7, 8\}$.
4. **Theorem 4 (FIRST-EVER Zero-Exception Universal $O(1)$-Constant $\Theta(q^{-2})$ Breaking Across ALL $q \ge 3$ and ALL $d \ge 2$):**
   - **ALL $q \ge 3, d \ge 2$ (zero exceptions!):** $\sup_{d \ge 2} \lambda^*_q(d, 1) \le 1 - \frac{1}{q} - \frac{1}{19 q^2}$ (first-ever $O(1)$-constant breaking of $q = 4, d = 2$).
   - **ALL $q \ge 3, d \ge 3$:** $\frac{1}{12 q^2}$; **ALL $q \ge 4, d \ge 3$:** $\frac{1}{6 q^2}$.
   - **ALL $q \ge 5$:** $\frac{1}{5 q^2}$ ($d \ge 2$) and $\frac{1}{4 q^2}$ ($d \ge 3$).
   - **ALL $q \ge 7, d \ge 2$:** $\frac{1}{2 q^2}$ (half the exact asymptotic gap $q^{-2}$!).

## Independent Verification

```bash
# 1. Dual AST-audited zero-float stdlib Python verifiers
python3 verify_zero_float.py
python3 verify_independent.py

# 2. Zero-dependency constructive Lean 4.31.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 hardcoded drop tables)
#    20 audited theorems: 5 zero-axiom, 2 [propext], 13 [propext, Quot.sound]
cd Lean4
lake build
lake env lean AuditAxioms.lean
```

## License
MIT License — see [LICENSE](LICENSE).
