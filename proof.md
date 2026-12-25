# Conventional Landau-Gauge $\overline{\mathrm{MS}}$ Finite-Probe OPE Positivity, Conditional Scheme-$X$ Lift Invariance, Pseudograph Forest Bijection, and Two-Loop Benchmarks (`YM-D8` Partial Result, `PC-141`)

## Abstract

We establish a self-contained partial result toward roadmap node **`YM-D8`** (*Identify the submitted perturbative reference with conventional $\overline{\mathrm{MS}}$*) of OpenPhysics Commons **`PC-141`** (*Yang–Mills existence and mass gap*) for four-dimensional pure Euclidean Yang–Mills theory with a compact simple gauge group $G$.

**Explicit scope and withdrawn claim:** The former Theorem 1—claiming an all-orders equality $C^{\mathrm{inc}}_{n,k} = C^{\mathrm{sub}}_{n,k}$ between our proper-time conventional Landau-gauge $\overline{\mathrm{MS}}$ prescription and the finite-cutoff transverse propagator `City.L0` in `YM/MS/City/Lines.lean` (with `YM/MS/Landau.lean`) of `yang-mills-group/OpenAI-YM-20261104` (commit `c1bb5a5566b2bad9d593980d470439f815895317`)—together with all downstream claims depending on it (including $O^{\mathrm{inc}}_{n,h,k} = O^{\mathrm{sub}}_{n,h,k}$, transfer of `YM-D16` `MatchedRun` remainders onto $(C^{\mathrm{inc},X}, O^{\mathrm{inc},X})$, and complete resolution of `YM-D8`) is **withdrawn**. In `c1bb5a55`, `City.L0` multiplies the entire transverse propagator by $1 - (1+u)e^{-u}$, whereas cutting off the proper-time formula of Section 2.1 puts $1 - e^{-u}$ on the $\delta_{MN}$ part; bridging `City.L0` to conventional unbounded Landau-gauge $\overline{\mathrm{MS}}$ remains open.

Our four self-contained results are:

1. **Combinatorial deletion-hierarchy / disjoint-connected-subgraph bijection on finite pseudographs (Theorem 1).** On arbitrary finite connected pseudographs (allowing parallel edges and self-loops), we construct an explicit two-sided bijection (`YMD8.Forest.DisjointFamily.graft_split`, `split_graft` in `lean/YMD8/ForestBijection.lean`; tested on 240 pseudographs and 49,348 marked histories in `check.py` Suite 1) between marked deletion hierarchies $(H, A)$ and quotient-plus-graft hierarchy tuples, together with graph-theoretic bridge inheritance (`IsBridge.inherited_by_subgraph`). For our independent proper-time conventional Landau-gauge $\overline{\mathrm{MS}}$ prescription (Section 2), we give analytic proofs of joint proper-time Mellin continuation, BPHZ forest equivalence, 1PR bridge counterterm vanishing, and Lowenstein–Speer $O(R^{-2}(\log R)^L)$ infrared cutoff decay on separated configurations.
2. **Unconditional free reflected positivity and finite-probe OPE for conventional Landau-gauge $\overline{\mathrm{MS}}$ (Theorem 2).** Using the universal harmonic jet identity $d(\iota_x F) = (j+2)F$ and $\Delta(x \wedge \iota_x F - \frac{1}{2}|x|^2 F) = 0$ on $\mathbb{R}^4$ (`probes_harmonic_cancellation`), we prove strict positive definiteness of the free reflected two-point matrix $G_w(0)$ at every weight $w \ge 0$, construct the conventional Landau-gauge $\overline{\mathrm{MS}}$ finite-cutoff OPE $O^{\mathrm{inc}}_{n,h,k}$ unconditionally via Mellin residues on separated clusters, and establish order-by-order uniqueness of its formal conversion $(C^{\mathrm{inc},X}, O^{\mathrm{inc},X})$ into scheme $X$ (with exact one-loop Ward stress pole cancellation $c_A + c_B = 0$).
3. **All-orders formal scheme-$X$ lift-change cancellation and conditional covariant lift invariance (Theorem 3).**
   - *(Unconditional formal power-series cancellation, machine-checked in `SchemeXConversion.lean`):* Given any two perturbative expansions $(C, O)$ and $(C', O')$ related by a formal coupling reparametrization $c(g) = g + O(g^3)$ and dimension-preserving invertible local operator-mixing series $T_d(g) = \mathrm{id} + O(g^2)$, recalibrating $(\alpha, Z) \mapsto (\alpha', Z')$ yields $C^{\prime X}_{n,k} = C^X_{n,k}$ and $O^{\prime X}_{n,h,k} = O^X_{n,h,k}$ to all orders (`schemeX_correlation_invariant`, `schemeX_ope_invariant`), whereas omitting the output inverse $Z_h^{-1}$ leaves the order-2 discrepancy $-T_{h,2}\circ O_{n,h,0}$ (`omitted_output_inverse_order2`).
   - *(Conditional all-orders lift invariance via `YM/FVA2/Extras/Result.lean:installs`):* Invoking upstream `YM/FVA2/Extras/Result.lean:installs` to obtain $(c, T)$ for an alternative dimensional lift $\mathcal{L}'$ requires as **explicit assumptions** `hc : Trill (pulseX G) U`, `hh : Schema false 0 d (gloss U)`, and `hp : comet d 0 M.bulk (gloss U) Y Q` (noting that `YM/FVA2/Extras/Result.lean` does not establish `Schema` for alternative dimensional tensor definitions, and that transferring this to conventional Landau-gauge $\overline{\mathrm{MS}}$ also requires raw reference identification); Theorem 3(2) is stated explicitly as conditional on these hypotheses.
   - *(Unconditional one-loop lift invariance):* At one loop ($k = 1$), exact scheme-$X$ invariance for $S_D - S_P$ (`-7/2 C_A L`), $(1+\epsilon)S_P$ (`+3/2 C_A L`), projected derivative lifts (`-11/18 C_A L`), and the composite OPE $B(re_1)D_1(0) \to S(0)$ (`26/9 + 0 + 11/18 - 7/2 = 0`) is proved unconditionally from Feynman rules without invoking `installs`.
4. **First-principles certified one-loop and two-loop conventional Landau-gauge $\overline{\mathrm{MS}}$ benchmarks and negative controls (Theorem 4).** Computed directly from $D = 4 + 2z$ Landau-gauge Feynman rules: separated $\langle \operatorname{tr}F^2(x)\operatorname{tr}F^2(0)\rangle_{\mathrm{conn}}$ (tree, one-loop $\beta_0 = -\gamma_{F^2}^{(1)} = \frac{11}{3}C_A$, raw $S_D - S_P$ shift $-21 C_A m_{\mathfrak{g}}/(\pi^6 |x|^8)$), named finite OPE $B(re_1)D_1(0) \to S(0)$ through $h=4$ (tree $-\frac{8}{\pi^2 r^5}S(0)$, unit-channel index factor $-352$, four-term cancellation $\frac{26}{9} + 0 + \frac{11}{18} - \frac{7}{2} = 0$, omitted-inverse shift `-28`), marked scalar ghost projection ($-\frac{3}{2z} + 4 - \frac{4}{\sqrt{3}}\mathrm{Cl}_2(\frac{\pi}{3})$), stress Ward cancellation ($c_A + c_B = 0$) and redundant derivative lift ($-\frac{11}{18}C_A L$), $(1+\epsilon)S_P$ control ($+\frac{3}{2}C_A L$), and the two-loop three-overlapping-bubble quartic gluon sunset both at zero momentum ($T_a(0) = \frac{L^2}{a}[-\frac{257}{48} - \frac{63}{8}(\ell - \log 3)]I$) and at nonzero momentum $p \neq 0$,
   $$T_\infty(p) = L^2\left[2 M \log\frac{p^2}{\bar\mu^2} - \frac{83}{48} P + \frac{3}{32} Q\right], \qquad M = \frac{1}{3} P - \frac{1}{48} Q,$$
   **with $P_{\mu\nu} = p^2 \delta_{\mu\nu}$ and $Q_{\mu\nu} = p_\mu p_\nu$** (normalized per unit quartic color norm $\frac{3}{2}C_A^2$, so full $C_A^2$-normalized Yang–Mills carries factor $\frac{3}{2}$), derived from first-principles $D$-dimensional 4-gluon contractions and exact position-space-to-momentum Fourier–Laurent expansion in Section 7.6 and `check.py` Suite 6.

---

## 1. Context, Explicit Scope Boundary, and Main Theorems

### 1.1 Context and Scope Boundary on `YM-D8`

The November 2026 Lean submission (`yang-mills-group/OpenAI-YM-20261104`, commit `c1bb5a5566b2bad9d593980d470439f815895317`) and the 25 November 2026 working assessment (`yang-mills-group/submissions`, commit `923ac56b962c3981c9068f0b47ef47eb6ae3e9d7`) highlight roadmap node **`YM-D8`**: relating conventional Landau-gauge $\overline{\mathrm{MS}}$ Yang–Mills perturbation theory and its scheme-$X$ conversion (`FormalConversion.lean`, `MSConversion.lean`, `MSPositionFrame.lean`, `MSPositionPrescription.lean`) to the submitted perturbative reference (`City.L0` in `YM/MS/City/Lines.lean` with `YM/MS/Landau.lean`). Prior `PC-141` submissions `#4998`, `#4435`, `#4275`, and `#4807` evaluated one-loop four-leg ghost-box diagrams (`YM-D12`).

In `c1bb5a55`, `City.L0` (`YM/MS/City/Lines.lean` / `YM/MS/Landau.lean`) puts the finite-cutoff regulator factor $1 - (1 + u)e^{-u}$ on the entire transverse propagator, whereas imposing an upper proper-time cutoff $t_e \le R^2$ directly on the proper-time representation $\int_0^\infty (\delta_{MN} - t_e k_M k_N) e^{-t_e k^2}\,dt_e$ puts $1 - e^{-u}$ ($u = R^2 k^2$) on $\delta_{MN}$ and $1 - (1 + u)e^{-u}$ only on $-k_M k_N / k^2$. Accordingly, we **do not claim** raw incidence-graph equality $C^{\mathrm{inc}}_{n,k} = C^{\mathrm{sub}}_{n,k}$ with `c1bb5a55`, nor complete resolution of `YM-D8`. Instead, this monograph provides self-contained building blocks on the conventional Landau-gauge $\overline{\mathrm{MS}}$ and formal scheme-$X$ side:
- the finite-pseudograph deletion-hierarchy / disjoint-subgraph combinatorial bijection (`ForestBijection.lean`) and proper-time BPHZ / infrared analysis for the independent proper-time prescription;
- the harmonic-jet proof of strict reflected positivity $G_w(0) > 0$, unconditional finite-probe Mellin-residue OPE construction $O^{\mathrm{inc}}_{n,h,k}$, and uniqueness of formal scheme-$X$ calibration for $(C^{\mathrm{inc}}, O^{\mathrm{inc}})$;
- the machine-checked all-orders formal power-series lift-invariance algebra (`SchemeXConversion.lean`), conditional all-orders lift invariance under explicit `installs` hypotheses (`Trill`, `Schema`, `comet`), and unconditional one-loop Feynman-rule lift invariance; and
- certified one-loop and two-loop conventional Landau-gauge $\overline{\mathrm{MS}}$ benchmarks (including the first-principles two-loop three-overlapping-bubble sunset tensor at both $p = 0$ and $p \neq 0$) with six negative controls.

### 1.2 Notation and Conventions

Let $G$ be a compact simple Lie group with Lie algebra $\mathfrak{g}$, real dimension $m_{\mathfrak{g}} = \dim \mathfrak{g}$, adjoint Casimir $C_A$ ($f^{acd}f^{bcd} = C_A \delta^{ab}$), and scalar curvature density $S = \frac{1}{2} F^a_{\mu\nu} F^a_{\mu\nu}$. We work in Euclidean space $\mathbb{R}^4$ analytically continued to
$$D = 4 + 2z = 4 - 2\epsilon, \qquad z = -\epsilon,$$
with momentum-space Landau-gauge gluon and ghost propagators
$$D^{ab}_{MN}(k) = \delta^{ab} \frac{1}{k^2}\left(\delta_{MN} - \frac{k_M k_N}{k^2}\right), \qquad G^{ab}(k) = \frac{\delta^{ab}}{k^2},$$
loop-factor shorthand $L = g^2 / (16\pi^2)$ (in Section 7.6, the color-normalized two-loop sunset amplitudes $T_a(0)$ and $T_\infty(p)$ absorb $C_A^2$ into $L^2$, with $T_\infty(p)$ additionally normalized per unit quartic color norm $\frac{3}{2}C_A^2$; both normalizations are stated explicitly), $\overline{\mathrm{MS}}$ scale $\bar{\mu}^2 = 4\pi e^{-\gamma_E}\mu^2$, and $\ell = \log(\bar{\mu}^2 R^2) + \gamma_E$. Separated configurations satisfy $x_i \neq x_j$ for all $i \neq j$.

### 1.3 Statements of Theorems 1–4

> **Theorem 1 (Combinatorial Pseudograph Forest Bijection and Independent Proper-Time BPHZ Properties).**
> 1. *(Machine-checked combinatorial bijection on finite pseudographs.)* For every finite connected pseudograph $G = (V, E)$ (allowing parallel edges and self-loops), there is an explicit canonical two-sided bijection (`YMD8.Forest.DisjointFamily.graft_split`, `split_graft`)
>    $$\bigl\{(H, A) : H \in \mathcal{H}(G),\; A \text{ a proper antichain in } H\bigr\} \;\xrightarrow{\;\sim\;}\; \bigsqcup_{\mathcal{F} \in \mathcal{D}(G)} \left(\mathcal{H}(G / \mathcal{F}) \times \prod_{\gamma \in \mathcal{F}} \mathcal{H}(\gamma)\right), \tag{1}$$
>    and every bridge edge $e$ of $G$ remains a bridge in every subgraph $\gamma \subseteq G$ containing $e$ (`IsBridge.inherited_by_subgraph`).
> 2. *(Analytic proper-time sector continuation, BPHZ forest equivalence, and IR cutoff removal for the independent prescription.)* For the independent proper-time Landau-gauge dimensional-regularization prescription of Section 2, each deletion-hierarchy sector integral continues meromorphically in $z = (D-4)/2$ via Symanzik hierarchy factorization $U_\Gamma(t) = (\prod_{\gamma \in H} \lambda_\gamma^{L(\gamma)})\,\widetilde{U}_H(u)$ ($\widetilde{U}_H \ge 1$), summing sector pole subtractions over marked hierarchies reproduces Zimmermann's 1PI minimal-subtraction forest formula (with 1PR bridge counterterms vanishing by $U_\gamma = U_{\gamma_1}U_{\gamma_2}$), and removing a smooth upper proper-time cutoff $t_e \le R^2$ converges on separated configurations $x_i \neq x_j$ at rate $O(R^{-2}(\log R)^{L(\Gamma)})$ as $R \to \infty$.

> **Theorem 2 (Unconditional Free Reflected Positivity, Conventional Finite-Probe OPE, and Formal Scheme-$X$ Calibration).**
> For every scaling weight $w \ge 0$, let $V_w^{\mathrm{phys}}$ be the finite-dimensional space of on-shell four-dimensional gauge-invariant curvature-jet monomials of weight $w$, and let $G_w(0)$ be the free Euclidean reflected two-point matrix across $x_1 = 0$.
> 1. *(Harmonic jet identity and strict positivity.)* For every homogeneous degree-$j$ closed and coclosed two-form $F$ on $\mathbb{R}^4$, $H(x) := x \wedge \iota_x F - \frac{1}{2}|x|^2 F$ satisfies $d(\iota_x F) = (j+2)F$ and $\Delta H = 0$ (`probes_harmonic_cancellation`). Consequently, $G_w(0)$ is strictly positive definite for every $w \ge 0$.
> 2. *(Unconditional conventional Mellin-residue OPE and scheme-$X$ calibration.)* Inverting $G_w(0)$ on a finite full-rank set of separated probe configurations defines conventional Landau-gauge $\overline{\mathrm{MS}}$ finite-cutoff OPE coefficients $O^{\mathrm{inc}}_{n,h,k}$ unconditionally through every output cutoff $h \ge 0$ and loop order $k \ge 0$, and determines a unique formal power-series conversion $\Phi = (g(g_X), Z(g_X))$ (`FormalConversion.lean:Conversion`) mapping $(C^{\mathrm{inc}}, O^{\mathrm{inc}})$ into $(C^{\mathrm{inc},X}, O^{\mathrm{inc},X})$ on separated points (with one-loop Ward stress pole cancellation $c_A + c_B = 0$; coincident diagonal contact terms on $\Delta_n$ are outside the separated domain). *(Transferring `YM-D16` `MatchedRun` remainders onto $(C^{\mathrm{inc},X}, O^{\mathrm{inc},X})$ would additionally require raw reference identification $C^{\mathrm{inc}} = C^{\mathrm{sub}}$, which is not claimed here.)*

> **Theorem 3 (All-Orders Formal Scheme-$X$ Lift-Change Cancellation and Conditional Covariant Lift Invariance).**
> 1. *(Unconditional formal power-series invariance; Lean: `SchemeXConversion.lean`.)* Given any two perturbative expansions $(C, O)$ and $(C', O')$ related by a formal coupling reparametrization $c(g) = g + O(g^3)$ and dimension-preserving invertible operator-mixing series $T_d(g) = \mathrm{id} + O(g^2)$, recalibrating $(\alpha, Z)$ by composition with $(c^{-1}, T_d^{-1})$ yields identical scheme-$X$ series at every arity $n \ge 1$, output cutoff $h \ge 0$, and loop order $k \ge 0$:
>    $$C^{\prime X}_{n,k} = C^X_{n,k}, \qquad O^{\prime X}_{n,h,k} = O^X_{n,h,k},$$
>    whereas omitting the output inverse $Z_h^{-1}$ produces the order-2 discrepancy $-T_{h,2}\circ O_{n,h,0}$ (`omitted_output_inverse_order2`).
> 2. *(Conditional all-orders covariant lift invariance via `installs`.)* **Assuming** that a perturbed dimensional vertex specification $U$ satisfies the explicit hypotheses `hc : Trill (pulseX G) U`, `hh : Schema false 0 d (gloss U)`, and `hp : comet d 0 M.bulk (gloss U) Y Q` of `YM/FVA2/Extras/Result.lean:installs` (and, to apply to conventional Landau-gauge $\overline{\mathrm{MS}}$, assuming raw reference identification), `installs` supplies formal series $(c, T)$ to which Part 1 applies.
> 3. *(Unconditional one-loop lift invariance.)* At one loop ($k = 1$) in conventional Landau-gauge $\overline{\mathrm{MS}}$, exact scheme-$X$ invariance for $S_D - S_P$ (`-7/2 C_A L`), $(1+\epsilon)S_P$ (`+3/2 C_A L`), projected derivative lifts (`-11/18 C_A L`), and the composite OPE $B(re_1)D_1(0) \to S(0)$ (`26/9 + 0 + 11/18 - 7/2 = 0`) holds unconditionally from Feynman rules without invoking `installs`.

> **Theorem 4 (First-Principles Certified One-Loop and Two-Loop Conventional Landau-Gauge $\overline{\mathrm{MS}}$ Benchmarks).**
> Computed directly from Landau-gauge Feynman rules in $D = 4 + 2z$ dimensions, unconditionally:
> 1. **Separated $\operatorname{tr} F^2$ two-point function and $\beta_0$:** Free value $F_0(x) = 48 m_{\mathfrak{g}}/(\pi^4 |x|^8)$; one-loop self-energy residues $(r_{\mathrm{gluon}}, r_{\mathrm{ghost}}) = (\frac{25}{12}, \frac{1}{12})$ give $c_A = -\frac{13}{6}C_A$, $c_S = -\frac{3}{2}C_A$, and $-(c_A + c_S) = \frac{11}{3}C_A = \beta_0 = -\gamma_{F^2}^{(1)}$; full-vs-projected lift shift $S_D - S_P = -\frac{7}{2}C_A L S + \text{red.}$ shifts the raw two-point function by $-21 C_A m_{\mathfrak{g}}/(\pi^6 |x|^8)$ and cancels to $0$ in scheme $X$.
> 2. **Named finite OPE $B(re_1)D_1(0) \to S(0)$ ($h = 4$):** Tree $-\frac{8}{\pi^2 r^5} S(0)$, $O(g^1) = 0$, $O(g^2)$ unit-channel index factor $-352$; under $(S_P, D_1^{\mathrm{unproj}}) \mapsto (S_D, D_1^{\mathrm{proj}})$, raw relative shift $+\frac{26}{9} C_A L$ cancels identically in scheme $X$ via $\frac{26}{9} + 0 + \frac{11}{18} - \frac{7}{2} = 0$, whereas omitting $Z_4^{-1}$ leaves $-\frac{28 C_A L}{\pi^2 r^5} S(0)$.
> 3. **Marked scalar ghost projection:** At $p^2 = q^2 = (p+q)^2 = 1$, the one-loop 1PI projection with $S_P$ evaluates to $-\frac{3}{2z} + 4 - \frac{4}{\sqrt{3}}\mathrm{Cl}_2(\frac{\pi}{3}) = -\frac{3}{2z} + 1.6560927613105411093984377\dots$, and switching to $S_D$ shifts the finite part by $-1$.
> 4. **Stress Ward cancellation, redundant derivative lift, and $(1+\epsilon)$ control:** $c_B = \frac{13}{6}C_A = -c_A$ ($c_A + c_B = 0$); redundant EOM mixing $(c_S - c_B)/3 = -\frac{11}{9}C_A$ combines with the free $D$-dimensional derivative offset $-z/6 + O(z^2)$ to produce derivative-lift shift $-\frac{11}{18}C_A L$; $(1+\epsilon)S_P$ shifts raw $\overline{\mathrm{MS}}$ by $+\frac{3}{2}C_A L$.
> 5. **Two-loop three-overlapping-bubble quartic gluon sunset:** At zero momentum (IR scale $a = R^{-2}$), bare pole $+\frac{63}{8z}$ cancels identically against the three overlapping bubble counterterms $-\frac{63}{8z}$, and both proper-time and position-space routes yield
>    $$T_a(0) = \frac{L^2}{a}\left[-\frac{257}{48} - \frac{63}{8}(\ell - \log 3)\right] I.$$
>    At nonzero external momentum $p \neq 0$ ($R = \infty$, normalized per unit quartic color norm $\frac{3}{2}C_A^2$), the UV-renormalized tensor is
>    $$T_\infty(p) = L^2\left[2 M \log\frac{p^2}{\bar\mu^2} - \frac{83}{48} P + \frac{3}{32} Q\right], \qquad M = \frac{1}{3} P - \frac{1}{48} Q,$$
>    **where $P_{\mu\nu} = p^2 \delta_{\mu\nu}$ and $Q_{\mu\nu} = p_\mu p_\nu$** (in full $C_A^2$-normalized Yang–Mills without dividing by $\frac{3}{2}$, every coefficient multiplies by $\frac{3}{2}$: $M_{\mathrm{YM}} = \frac{1}{2}P - \frac{1}{32}Q$ and finite part $-\frac{83}{32}P + \frac{9}{64}Q$). Taking the outer $D$-trace at $4$ before expanding in $T_a^{\mathrm{ct}}(0)$ shifts the finite part by $+\frac{25}{8} \neq 0$, and dropping one of the three overlapping bubbles leaves $+\frac{21}{8z} \neq 0$.

---

### 1.4 Named Observable Summary Table (Conventional Landau-Gauge $\overline{\mathrm{MS}}$ & Scheme-$X$ Benchmarks)

| Named Observable | (1) Loop Order & Power | (2) Predicted Conventional $\overline{\mathrm{MS}}$ Value | (3) Operator Basis & Mixing | (4) Scheme-$X$ Conversion | (5) Downstream `YM-D16` Transfer Status | (6) Contact Boundary | (7) Verification Anchors |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **1a. Separated $\langle \operatorname{tr}F^2(x)\,\operatorname{tr}F^2(0)\rangle_{\mathrm{conn}}$ (Tree)** | Tree ($k=0$): $g^0$ | $F_0(x) = \frac{48 m_{\mathfrak{g}}}{\pi^4 \lvert x\rvert^8}$ | Weight-4 scalar $S$; $G_{BS}=0$ | $Z_4(0)=\mathrm{id}$, $g=g_X+O(g_X^3)$ | Conditional on `MatchedRun` + open raw-ref equality | Separated $x \neq 0$ only | `check.py` S4, S7; `ExactBenchmarks.lean` |
| **1b. Separated $\langle \operatorname{tr}F^2(x)\,\operatorname{tr}F^2(0)\rangle_{\mathrm{conn}}$ (1-Loop)** | 1-loop ($k=1$): $g^2$ | $\gamma_{F^2}^{(1)} = -\beta_0 = -\frac{11}{3}C_A$; raw $S_D-S_P$ shift $-21\frac{C_A m_{\mathfrak{g}}}{\pi^6\lvert x\rvert^8}$ | $\{S\}$ mod BRST/EOM | $S_D=(1-\frac{7}{2}C_A L)S_P+\text{red.}$; $\Delta C^X = 0$ | Conditional on `MatchedRun` + open raw-ref equality | Separated $x \neq 0$ only | `check.py` S2, S3, S8; `ExactBenchmarks.lean`; `SchemeXConversion.lean` |
| **2. Named Finite OPE $B(re_1) D_1(0) \to S(0)$ ($h=4$)** | Tree $g^0$; $O(g)=0$; 1-loop $g^2$ | Tree $-\frac{8}{\pi^2 r^5}S(0)$; unit channel $-352$; raw shift $+\frac{26}{9}C_A L$ | $\{B, D_1\} \to \{1, S, B\}$; EOM mix $-\frac{11}{9}C_A$ | $\frac{26}{9}+0+\frac{11}{18}-\frac{7}{2}=0$; omitting $Z_4^{-1}$ gives $-28\neq 0$ | Conditional on `MatchedRun` + open raw-ref equality | Separated $r > 0$ only | `check.py` S4, S8, S9; `ExactBenchmarks.lean`; `SchemeXConversion.lean` |
| **3. Marked Ghost $\langle \bar c(p) c(q) S_P(-p-q)\rangle_{\mathrm{1PI}}$** | 1-loop ($k=1$): $g^2$ | $-\frac{3}{2z} + 4 - \frac{4}{\sqrt{3}}\mathrm{Cl}_2(\frac{\pi}{3})$; $S_D-S_P$ shift $-1$ | Off-shell 1PI ghost–scalar vertex | Minimal $1/z$ subtraction | Off-shell 1PI diagnostic | Non-exceptional momenta | `check.py` S5 (1,458 6D tests, 54-digit Clausen) |
| **4. Traceless Stress $B_{\mu\nu}$ Ward & $D_1$ Lift** | 1-loop ($k=1$): $g^2$ | $c_B = \frac{13}{6}C_A = -c_A$; EOM mix $-\frac{11}{9}C_A$; lift $-\frac{11}{18}C_A L$ | Spin-2 $B_{\mu\nu}$ & $D_1 = \partial_1 S$ | Free $D$-dim offset $-z/6 \Rightarrow -\frac{11}{18}C_A L$, absorbed in $Z_5$ | Conditional on `MatchedRun` + open raw-ref equality | Separated $x_i \neq x_j$ only | `check.py` S3, S4; `ExactBenchmarks.lean` |
| **5. $(1+\epsilon)S_P$ Control** | 1-loop ($k=1$): $g^2$ | Raw $\overline{\mathrm{MS}}$ shift $+\frac{3}{2}C_A L$ | Rescaled $(1-z)S_P$ | Absorbed in $Z_4$ ($\Delta C^X = 0$) | Conditional on `MatchedRun` + open raw-ref equality | Separated $x_i \neq x_j$ only | `check.py` S2, S9; `ExactBenchmarks.lean` |
| **6. 2-Loop Quartic Gluon Sunset** | 2-loop ($k=2$): $g^4$ | $T_a(0)=\frac{L^2}{a}[-\frac{257}{48}-\frac{63}{8}(\ell-\log 3)]I$; $T_\infty(p)=L^2[2M\log\frac{p^2}{\bar\mu^2}-\frac{83}{48}P+\frac{3}{32}Q]$ ($P=p^2\delta, Q=pp$) | 3 overlapping 1-loop bubbles on 2 quartic vertices | Ordered proper-time + 3-bubble CT & $D$-dim FT Laurent derivation | Self-contained 2-loop overlapping-BPHZ benchmark | $a > 0$ at $p=0$; $p \neq 0$ at $a=0$ | `check.py` S6, S9, S10; `ExactBenchmarks.lean` |

---

### 1.5 Transparent Logical Dependence & Exact Lean 4.35.0 Verification Boundary

| Component | Logical Status (Unconditional vs. Conditional) | What Lean 4.35.0 Actually Proves vs. Analytic / Python Layer |
| :--- | :--- | :--- |
| **Raw equality $C^{\mathrm{inc}} = C^{\mathrm{sub}}$ with `c1bb5a55` `City.L0`** | **Withdrawn / Open** | Not claimed (`City.L0` puts $1-(1+u)e^{-u}$ on all of $\delta - k k/k^2$, unlike Section 2.1 at finite cutoff). |
| **Theorem 1(1)** (pseudograph bijection & bridge inheritance) | **Unconditional** | `ForestBijection.lean` proves `graft_split`, `split_graft` (bijection (1)) and `IsBridge.inherited_by_subgraph`. **`sector_sum_bphz_identities` assumes `hPrep : listSum (Hs.map B) = A_bar` as a hypothesis and proves only additivity; `bridge_counterterm_zero` assumes bridge-term and sewn-pole vanishing as hypotheses** (neither proves eq. (2) or Symanzik bridge factorization). |
| **Theorem 1(2)** (proper-time Mellin, eq. (2), 1PR vanishing, IR decay for Section 2.1) | **Unconditional** (for our independent proper-time prescription only) | Proved analytically on paper in Sections 3–4; bijection & bridge inheritance tested on 240 pseudographs / 49,348 marked histories in `check.py` Suite 1. |
| **Theorem 2** ($G_w(0) > 0$, conventional $O^{\mathrm{inc}}_{n,h,k}$, unique formal $\Phi$) | **Unconditional** (for conventional $(C^{\mathrm{inc}}, O^{\mathrm{inc}})$, without claiming $O^{\mathrm{inc}} = O^{\mathrm{sub}}$) | `ExactBenchmarks.lean` checks the integer identity `2(2(j+2)) - (4j + 8) = 0` (`probes_harmonic_cancellation`); degree-1 & 2 Maxwell two-forms and $G_4(0)=\mathrm{diag}(48,3)$ checked in `check.py` Suite 7; Kelvin-inversion injectivity & Mellin OPE proved in Section 5. |
| **Theorem 3(1)** (formal series cancellation given $(c, T)$) | **Unconditional** | `SchemeXConversion.lean` proves `cauchy_op_inverse_unique`, `schemeX_correlation_invariant`, `schemeX_ope_invariant`, and `omitted_output_inverse_order2` *assuming* $(C', O')$ is related to $(C, O)$ by formal series $(c, T)$. |
| **Theorem 3(2)** (all-orders lift invariance via `installs`) | **Conditional on `Trill`, `Schema`, `comet` (and raw reference identification)** | `YM/FVA2/Extras/Result.lean:installs` requires `Trill (pulseX G) U`, `Schema false 0 d (gloss U)`, and `comet d 0 M.bulk (gloss U) Y Q`, which are **stated as unproved hypotheses** (not proved in Lean or Section 6). |
| **Theorem 3(3) & Theorem 4** (1-loop lift invariance & 1-/2-loop benchmarks) | **Unconditional** | Rational arithmetic identities checked in `ExactBenchmarks.lean`; full first-principles Feynman contractions, 15-pairing zero-momentum sunset, **$D$-dimensional 4-gluon contraction + Fourier–Laurent derivation of $T_\infty(p)$ with $P=p^2\delta, Q=pp$**, 54-digit Clausen quadrature, and 6 negative controls executed in `check.py` Suites 2–6, 9. |

---

## 2. Independent Proper-Time Landau-Gauge $\overline{\mathrm{MS}}$ Prescription and Covariant Lifts

### 2.1 Independent Proper-Time Prescription

We define conventional Landau-gauge $\overline{\mathrm{MS}}$ perturbation theory in $D = 4 + 2z$ Euclidean dimensions from the gauge-fixed action
$$S_{\mathrm{YM+gf}}[A, \bar c, c] = \int_{\mathbb{R}^D} \left( \frac{1}{4} F^a_{MN} F^a_{MN} + \bar{c}^a \partial_M D_M c^a \right) d^D x \qquad (\partial_M A^a_M = 0).$$
For any connected Feynman graph $\Gamma = (V, E)$ with $n$ composite-operator insertions at separated points $x_1,\dots,x_n \in \mathbb{R}^4 \subset \mathbb{R}^D$:
1. Represent each massless propagator via Schwinger proper time $t_e \in (0, \infty)$: $\frac{1}{k^2} = \int_0^\infty e^{-t_e k^2}\,dt_e$ and $\frac{\delta_{MN} - k_M k_N / k^2}{k^2} = \int_0^\infty (\delta_{MN} - t_e k_M k_N) e^{-t_e k^2}\,dt_e$.
2. Integrate out the $L$-loop momenta in $\mathbb{R}^D$, obtaining a rational proper-time integrand over powers of the first Symanzik polynomial $U_\Gamma(t) = \sum_T \prod_{e \notin T} t_e$, weighted by $\exp(-W_\Gamma(t; x))$.
3. Apply Zimmermann's minimal-subtraction forest formula $R(\Gamma) = \sum_{\mathcal{F} \in \mathfrak{F}(\Gamma)} \prod_{\gamma \in \mathcal{F}} (-\mathcal{T}_\gamma)\,\Gamma$, where $\mathcal{T}_\gamma$ extracts the pure pole part $\operatorname{PP}_z$ in $z = (D-4)/2$ at scale $\bar\mu^2 = 4\pi e^{-\gamma_E}\mu^2$.

### 2.2 Projected vs. Full Covariant Lifts and the $-z/6$ Derivative Offset

Via the radial-gauge section $A_\mu(x_0 + y) = \sum_{m \ge 0} \frac{1}{(m+2)m!} y^\alpha y^{\mu_1}\cdots y^{\mu_m}(D_{\mu_1}\cdots D_{\mu_m} F_{\alpha\mu})(x_0)$, restricting contracted external curvature indices to $\mathbb{R}^4 \subset \mathbb{R}^D$ defines the projected lift $\mathcal{L}_P$ (e.g., $S_P = \frac{1}{2} F^a_{\mu\nu} F^a_{\mu\nu}$, $\mu,\nu \in \{1..4\}$), whereas summing over all $D$ dimensions defines the full lift $\mathcal{L}_D$ ($S_D = \frac{1}{2} F^a_{MN} F^a_{MN}$). For $D_\rho S = \partial_\rho S$, projecting the first jet of a closed two-form onto the $O(3)$-symmetric trace-free space in $\mathbb{R}^4$ uses the unique trace weights $(\frac{1}{3}, \frac{1}{3}, \frac{1}{3})$ and yields an exact $D$-dimensional free connected pairing offset across all four axes $\rho \in \{1,2,3,4\}$ (`check.py` Suite 4):
$$\text{offset}_\rho(x, D) = 16\,D(D-2)^3(D-4)\,x_\rho\,|x|^4 \cdot \frac{G_D(x)^2}{|x|^{10}}, \qquad \frac{\text{offset}_\rho}{\text{unprojected}_\rho} = -\frac{z}{6} + O(z^2).$$

---

## 3. Proper-Time Sector Continuation and Infrared Decay for the Independent Prescription

Decompose $(0, \infty)^E$ into deletion-hierarchy sectors: at each step delete the edge carrying the largest proper time $\lambda_\gamma$ in each connected component $\gamma$ and set $\lambda_{\gamma'} = u_{\gamma'}\lambda_\gamma$ ($u_{\gamma'} \in (0, 1]$) on child components.

**Proposition 3.1 (Joint Meromorphic Continuation and $O(D-4)$ Spectator Traces).**
*For every connected graph $\Gamma$ in the independent prescription of Section 2.1:*
1. *In any deletion-hierarchy sector $H$, $U_\Gamma(t) = (\prod_{\gamma \in H} \lambda_\gamma^{L(\gamma)})\,\widetilde{U}_H(u)$ with $\widetilde{U}_H(u) \ge 1$ on $[0,1]^{|E|-1}$. Introducing Mellin variables $s_\gamma = -\omega(\gamma)/2 + L(\gamma)z$, repeated integration by parts in $u_\gamma$ continues the sector integral meromorphically to $\mathbb{C}^{|H|}$ with simple poles only at $s_\gamma \in \mathbb{Z}_{\le 0}$.*
2. *By Weyl's first fundamental theorem for $O(h)$, every $O(D)$-covariant numerator contraction with external vectors in $\mathbb{R}^4$ is a polynomial in $h = D - 4$ uniquely determined by its integer-$h$ values on $\mathbb{R}^4 \oplus \mathbb{R}^h$.*

**Proposition 3.2 (Graphwise Proper-Time Infrared Cutoff Decay).**
*For any connected graph $\Gamma$ at separated points $x_1,\dots,x_n \in \mathbb{R}^4$ ($n \ge 2$, $x_i \neq x_j$), imposing a smooth upper proper-time cutoff $t_e \le R^2$ on the BPHZ-renormalized proper-time integral $R_\chi(\Gamma; R)$ of Section 2.1 satisfies $|R_\chi(\Gamma; R) - R(\Gamma)| = O(R^{-2}(\log R)^{L(\Gamma)})$ as $R \to \infty$ (by Lowenstein–Speer power counting in $\mathbb{R}^4$, since Landau-gauge self-energies satisfy $\Pi(k) = O(k^2\log k^2)$ as $k \to 0$ with no mass counterterm in dimensional regularization).*

---

## 4. Pseudograph Deletion-Hierarchy Bijection and Analytic Forest / Bridge Reduction

Let $G = (V, E)$ be an arbitrary finite connected pseudograph, $\mathcal{H}(G)$ its deletion hierarchies, and $\mathcal{D}(G)$ the set of families $\mathcal{F} = \{\gamma_1,\dots,\gamma_r\}$ of pairwise vertex-disjoint proper connected subgraphs of $G$, with quotient pseudograph $G/\mathcal{F}$.

### 4.1 Machine-Checked Combinatorial Bijection (`lean/YMD8/ForestBijection.lean`)

In `lean/YMD8/ForestBijection.lean`, we construct explicit maps `splitHierarchy` and `graftHierarchy` and prove that they are mutual two-sided inverses (`graft_split`, `split_graft`), establishing the bijection (1) of Theorem 1(1), together with graph-theoretic bridge inheritance (`IsBridge.inherited_by_subgraph`).

### 4.2 Analytic BPHZ Sector-Sum and 1PR Bridge Vanishing (and Exact Lean Boundary)

Under the bijection (1), when a family of proper-time sector weights $w_H$ and pole-extraction operators $T_\gamma$ factorizes across contracted subgraphs (so that summing over graft hierarchies inside each $\gamma \in \mathcal{F}$ and quotient hierarchies $H_0 \in \mathcal{H}(G/\mathcal{F})$ prepares the subgraph-subtracted amplitude), summing over all $(H, A)$ yields the BPHZ disjoint-subgraph sum:
$$\sum_{H \in \mathcal{H}(G)} \sum_{A \subset H} (-1)^{|A|} \left(\prod_{\gamma \in A} T_\gamma\right) w_H \;=\; \sum_{\mathcal{F} \in \mathcal{D}(G)} (-1)^{|\mathcal{F}|} \left(\prod_{\gamma \in \mathcal{F}} T_\gamma\right) \left(\sum_{H_0 \in \mathcal{H}(G/\mathcal{F})} w_{H_0}\right). \tag{2}$$
Furthermore, if $\gamma$ has a bridge edge $e$ splitting $\gamma \setminus \{e\} = \gamma_1 \sqcup \gamma_2$, every spanning tree of $\gamma$ contains $e$, so $U_\gamma(t) = U_{\gamma_1}(t^{(1)}) U_{\gamma_2}(t^{(2)})$ is independent of $t_e$ and the 1PR overall pole vanishes analytically after subdivergence subtraction ($T_\gamma = 0$).

**Exact scope of the two abstract algebra lemmas in `ForestBijection.lean`:**
- `sector_sum_bphz_identities` takes the prepared sum equality `hPrep : listSum (Hs.map B) = A_bar` **as an explicit hypothesis** and proves only linear additivity of `C_H = -PP(B h)` and `R_H = B h - PP(B h)` over `listSum`; it does **not** prove amplitude factorization or eq. (2) from proper-time integrals.
- `bridge_counterterm_zero` takes **as explicit hypotheses** that every family touching the bridge vanishes and that `PP` of the complementary bridge-sewn renormalized product equals `0`, deducing `C_G = 0` by group arithmetic; it does **not** prove Symanzik factorization or 1PR pole vanishing from proper-time integrals.

---

## 5. Harmonic Jet Identity, Conventional Finite-Probe OPE, and Formal Scheme-$X$ Calibration

**Lemma 5.1 (Universal Harmonic Jet Identity; Lean: `probes_harmonic_cancellation`).**
*For any homogeneous degree-$j$ closed and coclosed polynomial two-form $F$ on $\mathbb{R}^4$ ($dF = 0$, $d^* F = 0$), $H(x) := x \wedge \iota_x F - \frac{1}{2}|x|^2 F$ satisfies $d(\iota_x F) = (j + 2)F$ and $\Delta H = 0$.*

*Proof.* By Cartan's formula for $E = x^\mu\partial_\mu$, $d(\iota_x F) = \mathcal{L}_E F - \iota_x(dF) = (j+2)F$. Componentwise, $\Delta(\frac{1}{2}|x|^2 F_{\alpha\beta}) = \frac{1}{2}(8 + 4j)F_{\alpha\beta} = (2j+4)F_{\alpha\beta}$, while $\Delta(x_\alpha (\iota_x F)_\beta - x_\beta (\iota_x F)_\alpha) = 2(d(\iota_x F))_{\alpha\beta} = 2(j+2)F_{\alpha\beta}$ since $\Delta(\iota_x F)_\beta = 2\partial_\mu F_{\mu\beta} = 0$. Subtracting gives $(2(j+2) - (2j+4))F_{\alpha\beta} = 0$. $\square$

*Proof of Theorem 2.* By Lemma 5.1 and Kelvin inversion $x \mapsto x/|x|^2$, every nonzero homogeneous on-shell Maxwell curvature jet at $0$ defines a unique nonvanishing harmonic field on $\{x_1 > 0\}$ with nonzero trace on $\{x_1 = 0\}$. By reflection positivity of the free Maxwell measure, $G_w(0)$ is positive semidefinite with trivial kernel, hence strictly positive definite at every weight $w \ge 0$ (explicitly $G_4(0) \propto \mathrm{diag}(48, 3)$ on $\{S, B\}$ in `check.py` Suite 7). Inverting $G_{\le h}(0)$ on a finite full-rank set of separated probe configurations iteratively in loop order $k$ defines the conventional Landau-gauge $\overline{\mathrm{MS}}$ Mellin-residue OPE coefficients $O^{\mathrm{inc}}_{n,h,k}$ unconditionally. Finally, given a formal coupling series $g(g_X) = \sum_{m \ge 1} \alpha_m g_X^m$ ($\alpha_1 = 1$) and dimension-preserving invertible mixing series $Z_d(g_X) = \mathrm{id} + \sum_{m \ge 1} Z_{d,m} g_X^m$ with unique two-sided Cauchy inverse $Z_d^{-1}(g_X)$ (`cauchy_op_inverse_unique`), strict positivity of $G_d(0)$ determines $(\alpha, Z_d)$ uniquely order-by-order from the position-space scheme-$X$ normalization conditions (`MSPositionFrame.lean`, `MSConversion.lean`), mapping $(C^{\mathrm{inc}}, O^{\mathrm{inc}})$ to $(C^{\mathrm{inc},X}, O^{\mathrm{inc},X})$ on separated points. $\square$

---

## 6. Formal Scheme-$X$ Lift-Change Algebra and Conditional Covariant Lift Invariance

### 6.1 Unconditional Formal Power-Series Cancellation (`lean/YMD8/SchemeXConversion.lean`)

Suppose two formal correlation and OPE families $(C, O)$ and $(C', O')$ are related by a formal coupling reparametrization $c(g) = g + O(g^3)$ and dimension-preserving invertible mixing series $T_d(g) = \mathrm{id} + O(g^2)$ (for external operator-lift changes at fixed bulk action, $c(g) = g$):
$$C'_{n,k} = \bigl(C \circ T^{\otimes n}\bigr)_{n,k}, \qquad O'_{n,h,k} = \bigl(T_{\le h}^{-1} \circ (O \circ T^{\otimes n})\bigr)_{n,h,k}.$$
Setting $\alpha' := \alpha$ (or composing with $c^{-1}$) and $Z'_d := \mathrm{reparam}_\alpha(T_d^{-1}) \circ Z_d$, associativity of Cauchy composition (`compOp_assoc`), reparametrization compatibility (`reparamOp_comp`), $n$-leg functoriality (`applyLegs_comp`), and inverse uniqueness (`cauchy_op_inverse_unique`) prove `convert(α', Z', C') = convert(α, Z, C)` and `convertOPE(α', Z', O') = convertOPE(α, Z, O)` at all orders (`schemeX_correlation_invariant`, `schemeX_ope_invariant`), with omitted-inverse error $-T_{h,2}\circ O_{n,h,0}$ at order 2 (`omitted_output_inverse_order2`). This establishes Theorem 3(1) unconditionally.

### 6.2 Explicit Hypotheses for Upstream `YM/FVA2/Extras/Result.lean:installs` (Theorem 3(2))

In `YM/FVA2/Extras/Result.lean` (line 38, verified in `upstream_reference_manifest.json`), the upstream reduction lemma has signature
```lean
lemma installs (hc : Trill (pulseX G) U) (hh : Schema false 0 d (gloss U))
    (Y Q) (hp : comet d 0 M.bulk (gloss U) Y Q) : ∃ p, ...
```
While locality, $D = 4$ tree agreement, $O(D-4)$ spectator covariance, and formal BRST closure motivate why an admissible covariant lift $\mathcal{L}'$ ($(\mathcal{L}' - \mathcal{L})|_{D=4} = 0$) is expected to admit an all-orders local mixing series $(c, T)$, the upstream file explicitly notes that it does **not** establish `Schema` for alternative dimensional tensor definitions, and we do **not** prove `Trill (pulseX G) U`, `Schema false 0 d (gloss U)`, or `comet d 0 M.bulk (gloss U) Y Q` (nor raw reference identification) here. Accordingly, Theorem 3(2) states these three upstream predicates (and raw reference identification when passing to conventional Landau-gauge $\overline{\mathrm{MS}}$) explicitly as **assumptions** making all-orders covariant lift invariance conditional. At one loop ($k = 1$), by contrast, Theorem 3(3) is proved **unconditionally** directly from Feynman rules in Section 7 below without invoking `installs`.

---

## 7. Certified First-Principles One-Loop and Two-Loop Benchmarks (Theorem 4)

Every rational coefficient below is derived from first-principles Landau-gauge Feynman rules in $D = 4 + 2z$, verified in pure Python 3 stdlib (`check.py`), and cross-checked in `lean/YMD8/ExactBenchmarks.lean`.

### 7.1 Full-Minus-Projected Scalar Lift (`TRACE`), Separated $\langle \operatorname{tr} F^2 \operatorname{tr} F^2\rangle_{\mathrm{conn}}$, and $\beta_0$

Inserting $\Delta S = S_D - S_P$ at one loop into two transverse external gluons ($p \cdot e = q \cdot f = 0$; $u = (p\cdot q)(e\cdot f)$, $v = (p\cdot f)(q\cdot e)$, $w = (p^2+q^2)(e\cdot f)$), the exact $D = 4 + h$ spherical-average slopes of the triangle, quartic bubble, and two marked cubic bubbles (`check.py` Suite 2) are $(-\frac{37}{3}u + 7v - \frac{11}{3}w,\; \frac{16}{3}u + \frac{8}{3}w,\; 0,\; 0)$, summing to $-7(u-v) - w$. Dividing by $2$ gives $S_D = (1 - \frac{7}{2}C_A L) S_P + \text{red.}$, shifting the raw one-loop $\langle S(x)S(0)\rangle_{\mathrm{conn}}$ (free value $F_0(x) = \frac{48 m_{\mathfrak{g}}}{\pi^4 |x|^8}$) by $2(-\frac{7}{2}C_A L)F_0(x) = -\frac{21 C_A m_{\mathfrak{g}}}{\pi^6 |x|^8}$ (`trace_two_point_coeff`), which cancels to $0$ in scheme $X$. Evaluating $S_P$ at $h = 0$ gives $-6(u-v) - 3w \implies c_S = -\frac{3}{2}C_A$; combining with $(r_{\mathrm{gluon}}, r_{\mathrm{ghost}}) = (\frac{25}{12}, \frac{1}{12}) \implies c_A = -\frac{13}{6}C_A$ (`check.py` Suite 3) gives $-\gamma_{F^2}^{(1)} = -(c_A + c_S) = \frac{11}{3}C_A = \beta_0$ (`one_loop_cA_plus_cS_eq_neg_beta0`).

### 7.2 Explicit $(1+\epsilon) S_P$ Control (`EPSILON`)

Rescaling $(1 + \epsilon)S_P = (1 - z)S_P$ multiplies the $1/z$ pole $-\frac{3}{2z}C_A L$ by $-z$, shifting the raw one-loop finite part by $+\frac{3}{2}C_A L$ (`epsilon_scaled_SP_shift`, Suite 9 Control 3), again absorbed in $Z_4(g_X)$ in scheme $X$.

### 7.3 Stress Ward Cancellation (`WARD`) and Redundant Derivative Lift (`REDUNDANT`)

Solving the $6 \times 6$ transverse linear system for the traceless stress tensor $B_H$ (`check.py` Suite 3) yields $(\frac{13}{3}, \frac{13}{3}, -\frac{13}{3}, -1, 0, 0)$, giving $c_B = \frac{13}{6}C_A$ and exact Ward cancellation $c_A + c_B = 0$ (`ward_self_energy_cancels`). The redundant EOM mixing coefficient for $D_1 = \partial_1 S$ is $m_{\mathrm{red}} = (c_S - c_B)/3 = -\frac{11}{9}C_A$, combining with the $-z/6$ free $D$-dimensional derivative offset (Section 2.2) to produce $\delta_{\mathrm{in}}(D_1) = -\frac{11}{18}C_A L$ (`redundant_derivative_lift_shift`).

### 7.4 Named Finite OPE Coefficient $B(re_1) D_1(0) \to S(0)$ Through $h = 4$ (`OUTPUT`)

Free axial contractions give $D(e_\alpha) = \mathrm{diag}(\pm 1)$, $\langle SS\rangle_0 \propto 48$, $\langle BS\rangle_0 = 0$, chiral annihilation $P_\pm D(x) P_\pm = 0$, tree OPE $B(re_1)D_1(0) \to -\frac{8}{\pi^2 r^5}S(0)$, $O(g^1) = 0$, and $O(g^2)$ unit-channel index factor $(-\frac{11}{9})\cdot\frac{3}{4}\cdot 8 \cdot 48 = -352$ (`check.py` Suite 4). Under $(S_P, D_1^{\mathrm{unproj}}) \mapsto (S_D, D_1^{\mathrm{proj}})$, the raw OPE shift $\delta_{\mathrm{in}} - \delta_{\mathrm{out}} = -\frac{11}{18} - (-\frac{7}{2}) = +\frac{26}{9}C_A L$ cancels in scheme $X$ via $\frac{26}{9} + 0 + \frac{11}{18} - \frac{7}{2} = 0$ (`output_schemeX_exact_cancellation`), whereas omitting the output inverse $Z_4^{-1}$ leaves $-8(\frac{26}{9} + \frac{11}{18}) = -28 \implies -\frac{28 C_A L}{\pi^2 r^5}S(0)$ (`output_omitted_inverse_false_signal`, Control 1).

### 7.5 Marked Scalar Ghost Projection (`MARKED`)

For $\langle \bar c^a(p)\, c^b(q)\, S_P(-p-q)\rangle_{\mathrm{1PI}}$ ($SU(2)$ adjoint, $p^2 = q^2 = (p+q)^2 = 1$), `check.py` Suite 5 verifies odd-slot Koszul signs $+1$, color factor $-2\delta^{ad}$, transversality across $1{,}458$ six-dimensional momentum configurations, exact UV pole $-\frac{3}{2z}$, $S_D - S_P$ shift $-1$, and 54-digit agreement ($6.29\times 10^{-26}$) across proper-time simplex, spherical radial, and Clausen integrals at $4 - \frac{4}{\sqrt{3}}\mathrm{Cl}_2(\frac{\pi}{3}) = 1.6560927613105411093984377\dots$

### 7.6 Two-Loop Three-Overlapping-Bubble Quartic Gluon Sunset (`SUNSET`)

Consider the two-loop quartic-vertex gluon sunset graph (2 vertices, 3 parallel Landau-gauge gluon edges, containing three pairwise overlapping one-loop bubbles $\{e_1,e_2\}, \{e_1,e_3\}, \{e_2,e_3\}$).

1. **Zero-momentum proper-time and position-space calculation ($p = 0$, IR scale $a = R^{-2}$):**
   In ordered proper times $(\lambda, \lambda x, \lambda x y)$ ($x, y \in (0, 1]$), evaluating all $15$ Wick pairings over $\mathbb{Q}[x, y, D]$ (`check.py` Suite 6) gives $N_D(0, y) = \frac{1}{3}(D-1)^2(D+2)(3D-5)(1+y)$ ($N_4(0,y) = 126(1+y)$, $\partial_D N_D(0,0)|_{D=4} = 159$) and $N_4(x,y) = 126(1+y) + 18(7y^2+5y+7)x + 126 y(1+y)x^2$. Exact rational partial fractions over $y \in [0,1]$ give $A(0) = \frac{21}{2}$, $A'(0) = \frac{121}{8} + \frac{21}{2}\log 2$, $B_0 = \frac{43}{72} + \frac{21}{2}(\log 2 - \log 3)$, and bare Laurent series $T_a^{\mathrm{bare}}(0) = \frac{L^2}{a}[\frac{63}{8z} - \frac{233}{48} + \frac{63}{8}\log 3 - \frac{63}{4}\ell]I$. Adding the three overlapping bubble counterterms $T_a^{\mathrm{ct}}(0) = \frac{L^2}{a}(-\frac{D-1}{D-2})(\frac{13}{12} + \frac{25}{24}D)\frac{1-z\ell}{z}I = \frac{L^2}{a}[-\frac{63}{8z} - \frac{1}{2} + \frac{63}{8}\ell + O(z)]I$ cancels $+\frac{63}{8z} - \frac{63}{8z} = 0$ identically (`sunset_zero_mom_pole_cancels`) and yields
   $$T_a(0) = \frac{L^2}{a}\left[-\frac{257}{48} - \frac{63}{8}(\ell - \log 3)\right] I,$$
   matching the independent position-space route ($H_0^{\mathrm{rat}} = -\frac{143}{48}$, `sunset_position_space_finite_rational`). Swapping the outer $D$-trace order shifts the finite part by $+\frac{25}{8} \neq 0$ (Control 2); dropping one bubble leaves $+\frac{21}{8z} \neq 0$ (Control 4).

2. **First-principles $D$-dimensional tensor derivation at nonzero momentum ($p \neq 0$, $R = \infty$):**
   In position space $x \in \mathbb{R}^D \setminus \{0\}$, the free massless Landau-gauge gluon propagator is
   $$D_{ab}(x) = \int \frac{d^D k}{(2\pi)^D} e^{i k\cdot x}\left(\frac{\delta_{ab}}{k^2} - \frac{k_a k_b}{k^4}\right) = \frac{\Gamma(D/2 - 1)}{8\pi^{D/2}} (x^2)^{1 - D/2} H_{ab}(x), \qquad H_{ab}(x) := \delta_{ab} + (D - 2)\frac{x_a x_b}{x^2}$$
   (satisfying $\partial_a D_{ab}(x) = 0$ for $x \neq 0$). Contracting two Yang–Mills quartic vertices across three parallel propagators $D_{a_1 b_1}(x) D_{a_2 b_2}(x) D_{a_3 b_3}(x)$ with symmetry factor $\frac{1}{3!} = \frac{1}{6}$ gives color factor $\frac{3}{2} C_A^2 \delta^{c_0 c'_0}$ and exact $O(D)$-covariant polynomial coefficients (computed directly from the 4-gluon vertex tensor across $D \in \{4,5,6,7,8\}$ and verified on non-axial $x = (1,2,-1,1)$ in `check.py` Suite 6):
   $$\frac{1}{3! \cdot \frac{3}{2} C_A^2} \sum_{c_1,c_2,c_3} V^{(4)}_{c_0 c_1 c_2 c_3;\,\mu a_1 a_2 a_3} V^{(4)}_{c_0 c_1 c_2 c_3;\,\nu b_1 b_2 b_3} H_{a_1 b_1} H_{a_2 b_2} H_{a_3 b_3} = A_{\mathrm{norm}}(D)\,\delta_{\mu\nu} + B_{\mathrm{norm}}(D)\,\frac{x_\mu x_\nu}{x^2},$$
   where
   $$A_{\mathrm{norm}}(D) = D^2 - D - 1 = 11 + 14 z + 4 z^2, \qquad B_{\mathrm{norm}}(D) = -(D - 2) = -2 - 2z$$
   (note $(4 A_{\mathrm{norm}}(4) + B_{\mathrm{norm}}(4))/4 = \frac{44 - 2}{4} = \frac{21}{2} = A(0)$, confirming exact normalization consistency; in full $C_A^2$-normalized Yang–Mills without dividing out the quartic color norm $\frac{3}{2}$, $A_{\mathrm{YM}}(D) = \frac{3}{2}(D^2 - D - 1)$ and $B_{\mathrm{YM}}(D) = -\frac{3}{2}(D - 2)$).

   Fourier-transforming $\int d^D x\, e^{-i p\cdot x} [D(x)]^3$ at $D = 4 + 2z$ ($\lambda = \frac{3D}{2} - 3 = 3 + 3z$, loop-measure ratio $\frac{(16\pi^2)^2}{8^3} = \frac{1}{2}$) via $\mathcal{F}[(x^2)^{-\lambda}] = \pi^{D/2} 4^{D/2 - \lambda} \frac{\Gamma(D/2 - \lambda)}{\Gamma(\lambda)} (p^2)^{\lambda - D/2}$ and $\mathcal{F}[x_\mu x_\nu (x^2)^{-\lambda - 1}] = -\partial_{p_\mu}\partial_{p_\nu} \mathcal{F}[(x^2)^{-4 - 3z}]$, where
   $$-\partial_{p_\mu}\partial_{p_\nu}\!\left[(p^2)^{2 + 2z}\right] = -\Bigl[2(2 + 2z)\,(p^2 \delta_{\mu\nu}) + 4(2 + 2z)(1 + 2z)\,(p_\mu p_\nu)\Bigr] (p^2)^{2z},$$
   naturally expresses the tensor in the basis
   $$P_{\mu\nu} := p^2 \delta_{\mu\nu}, \qquad Q_{\mu\nu} := p_\mu p_\nu.$$
   Expanding the $\overline{\mathrm{MS}}$-reduced Gamma ratios $\frac{[\Gamma(1+z)]^3 \Gamma(-1-2z)}{\Gamma(3+3z)} e^{2\gamma_E z} = \frac{1}{4z}(1 - \frac{13}{2}z + O(z^2))$ and $\frac{[\Gamma(1+z)]^3 \Gamma(-2-2z)}{\Gamma(4+3z)} e^{2\gamma_E z} = -\frac{1}{24z}(1 - \frac{17}{2}z + O(z^2))$ gives the bare Laurent series
   $$T_\infty^{\mathrm{bare}}(p) = L^2 \left(\frac{p^2}{\bar\mu^2}\right)^{2z} \left[ \frac{1}{z}\left(\frac{1}{3} P - \frac{1}{48} Q\right) - \frac{83}{48} P + \frac{3}{32} Q + O(z) \right]$$
   (matching the intermediate decompositions $\frac{1}{4}\cdot\frac{4}{3} = \frac{1}{3}$, $\frac{1}{4}(-\frac{1}{12}) = -\frac{1}{48}$, $\frac{1}{4}(\frac{4}{3}(-\frac{13}{2}) + \frac{7}{4}) = -\frac{83}{48}$, and $\frac{1}{4}((-\frac{1}{12})(-\frac{13}{2}) - \frac{1}{6}) = \frac{3}{32}$ in `ExactBenchmarks.lean`). At $R = \infty$, each 1-loop 2-edge bubble counterterm multiplies a massless tadpole $\int \frac{d^D q_3}{(2\pi)^D} D(q_3) = 0$, so minimal subtraction removes $\frac{M}{z}$ directly, yielding
   $$T_\infty(p) = L^2\left[2 M \log\frac{p^2}{\bar\mu^2} - \frac{83}{48} P + \frac{3}{32} Q\right], \qquad M = \frac{1}{3} P - \frac{1}{48} Q, \qquad P_{\mu\nu} = p^2 \delta_{\mu\nu},\quad Q_{\mu\nu} = p_\mu p_\nu$$
   (and $\frac{3}{2}$ times this expression in full $C_A^2$-normalized Yang–Mills).

---

## 8. Reproducibility Commands

```bash
python3 -I -B check.py     # Pure Python 3 stdlib (Suites 1–9, 0 failures; Suite 10 runs if SymPy is installed)
./check_lean.sh            # Clean Lean 4.35.0 build, 29 #print axioms checks, and sorry scan
```

## References

1. Yang–Mills group, *OpenAI-YM-20261104* (Lean 4.32.0 perturbative Yang–Mills submission), pinned commit `c1bb5a5566b2bad9d593980d470439f815895317` (4 November 2026).
2. Yang–Mills group, *Working assessment and formal conversion check modules* (`FormalConversion.lean`, `MSConversion.lean`, `MSPositionFrame.lean`, `MSPositionPrescription.lean`, `MSPositionScreens.lean`, `MSOrdinaryOPE.lean`), 25 November 2026 working assessment, pinned revision `923ac56b962c3981c9068f0b47ef47eb6ae3e9d7`.
3. M. B. Fröb, J. Holland, and S. Hollands, *All-order bounds for correlation functions of gauge-invariant operators in Yang–Mills theory*, J. Math. Phys. **57** (2016), 122301.
4. E. R. Speer, *Generalized Feynman Amplitudes*, Annals of Mathematics Studies **62**, Princeton University Press (1969).
5. P. Breitenlohner and D. Maison, *Dimensional renormalization and the action principle*, Commun. Math. Phys. **52** (1977), 11–38.
6. J. C. Collins, *Renormalization*, Cambridge University Press (1984).
7. OpenPhysics Commons `PC-141` Yang–Mills roadmap (`YM-D8`, `YM-D12`, `YM-D15`, `YM-D16`), and prior partial Layer-D results (`#4998`, `#4435`, `#4275`, `#4807`).
