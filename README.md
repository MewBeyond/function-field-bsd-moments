# Mixed Leading Terms and Rank Tails in Towers of Quadratic Twists

> **状态声明 / Status:** 本仓库为 AI 协作研究预印本及配套 Lean 4.24.0 形式化开发，**尚未经过同行评审**。结论严格区分无条件与条件边界：所有解析 $`L`$-函数首项混合矩上界、加权与无权全塔解析/代数秩尾界、临界指数秩权推论以及 $`\mathbb{F}_3(t)`$ 上的超奇异归一化反例均**无条件成立**；仅将解析首项 $`D_{ia}`$ 识别为包含完整 Tate–Shafarevich 群（含 $`p`$-主部）、调节子与全局部因子的完整算术 BSD 首项 $`\mathcal{B}_{ia}`$ 依赖正特征全局函数域完整 BSD 假设（`P4`，Theorem 1.2）。
>
> *AI-collaborative research preprint and companion Lean 4.24.0 formalization (**not peer reviewed**). Hypothesis boundaries are separated explicitly: all analytic $`L`$-function leading-coefficient mixed moments, weighted and unweighted full-tower analytic and algebraic rank tails, critical-weight corollaries, and the supersingular normalization obstruction over $`\mathbb{F}_3(t)`$ are **unconditional**; identifying the analytic leading terms $`D_{ia}`$ with the full arithmetic BSD quotients $`\mathcal{B}_{ia}`$ (including the complete Tate–Shafarevich group with $`p`$-primary part, regulator, and all local factors) assumes `P4`, Theorem 1.2.*

---

## 论文与源码 / Paper & Artifacts

* **论文 PDF（17 页 A4，Tectonic 零警告复现）**：[paper/main.pdf](paper/main.pdf)
* **论文 LaTeX 源码与编译说明**：[paper/main.tex](paper/main.tex) · [paper/README.md](paper/README.md)
* **Lean 4.24.0 形式化总览与核验入口**：[lean/README.md](lean/README.md) · [lean/Conventions.lean](lean/Conventions.lean) · [lean/verify.ps1](lean/verify.ps1) · [lean/verify.log](lean/verify.log)
* **第三方许可说明**：[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md)

---

## 核心结果 / Main Results

**共同适用范围 / Common Scope：** 固定奇素数幂 $`q`$、$`\mathbb{F}_q`$ 上光滑射影几何连通曲线 $`B`$ 以及 $`K = \mathbb{F}_q(B)`$ 上 $`m \ge 1`$ 个正维阿贝尔簇 $`A_1, \ldots, A_m`$（维数 $`g_i \ge 1`$，允许重复、常值与等常值簇）。对所有充分大偶数 $`d`$，在分歧除子次数恰为 $`d`$ 的全部二次特征 $`\chi`$ 上等权各计一次（在全部常数域扩张 $`K_a = \mathbb{F}_{q^a}(B)`$ 上共享同一 $`[-1]`$-二次扭曲 $`A_{ia} = (A_i^\chi)_{K_a}`$）。固定非空有限下标集 $`\mathcal{I} \subset \{1, \ldots, m\} \times \mathbb{Z}_{\ge 1}`$、正实幂 $`k_{ia} > 0`$ 与实秩权 $`u_{ia} \in \mathbb{R}`$。

记 $`r_{ia}^{\mathrm{an}} = \mathrm{ord}_{s=1} L(A_{ia}, s)`$、$`D_{ia} = \lim_{s \to 1} L(A_{ia}, s) / ((s - 1) a \log q)^{r_{ia}^{\mathrm{an}}}`$（包含全部坏位局部因子，取惯性不变上的几何 Frobenius），并设

```math
W = \exp\!\left(\sum_{(i,a) \in \mathcal{I}} u_{ia} r_{ia}\right) \prod_{(i,a) \in \mathcal{I}} \left(\frac{D_{ia}}{d^{r_{ia}}}\right)^{k_{ia}}, \qquad
T_i = \sup_{a \ge 1} \frac{r_{ia}}{a}.
```

在共同良开集上取 $`\ell \ne p`$ 的一阶上同调层 $`V_i`$，记几何余不变空间 $`H_{ij} = ((V_i \otimes V_j)(1))_{\pi_1^{\mathrm{geom}}}`$、$`H_i^+ = ((\mathrm{Sym}^2 V_i)(1))_{\pi_1^{\mathrm{geom}}}`$、$`H_i^- = ((\wedge^2 V_i)(1))_{\pi_1^{\mathrm{geom}}}`$；记 $`c_{ij}(e)`$ 为几何 Frobenius $`F^e`$ 在 $`H_{ij}`$ 上特征值 $`1`$ 的代数重数，$`s_i(e)`$ 为 $`H_i^+`$ 与 $`H_i^-`$ 上相应重数之差，定义精确相关指数（第一项对有序对求和）：

```math
2\mathcal{E} = \sum_{(i,a),(j,b) \in \mathcal{I}} k_{ia} k_{jb} \gcd(a, b)\, c_{ij}\bigl(\mathrm{lcm}(a, b)\bigr) + \sum_{(i,a) \in \mathcal{I}} k_{ia} \gcd(a, 2)\, s_i\!\left(\frac{a}{\gcd(a, 2)}\right).
```

* **Theorem 1（跨常数域扩张的混合首项矩 / Mixed leading coefficients）**：无条件成立（含 $`\mathcal{E} < 0`$ 情形，**无任何额外 $`d^\varepsilon`$ 损失**，不宣称匹配下界）：

```math
\mathbb{E}_d W \ll d^{\mathcal{E}}.
```

  对正整数幂 $`k_{ia}`$，$`\mathcal{E}`$ 恰等于将各层 $`V_i`$ 与长度为 $`a`$ 的 Frobenius 循环置换表示张量并按重数 $`k_{ia}`$ 直和后，在 Tate 扭曲对称平方几何余不变空间上特征值 $`1`$ 的代数重数。在 `P4`（Theorem 1.2）下，$`r_{ia}^{\mathrm{alg}} = r_{ia}^{\mathrm{an}}`$ 且 $`D_{ia}`$ 精确等于完整算术 BSD 首项

```math
\mathcal{B}_{ia} = \frac{\#\mathrm{Sha}(A_{ia}/K_a)\,\mathrm{Reg}(A_{ia}/K_a)\,(q^a)^{\chi(B_a, \mathrm{Lie}\,\mathcal{A}_{ia})}\prod_{v \in |B_a|} c_v}{\#A_{ia}(K_a)_{\mathrm{tors}}\,\#A_{ia}^t(K_a)_{\mathrm{tors}}\,(a\log q)^{r_{ia}}}.
```

* **Theorem 2 & Corollary 1（加权与无权全塔秩尾及临界权 / Full-tower rank tails & critical weight）**：对任意 $`i \in \{1, \ldots, m\}`$（即使 $`i`$ 未出现在 $`\mathcal{I}`$ 中），存在常数 $`C`$ 使得对所有实数 $`R \ge 2`$ 一致成立（含无权情形 $`W = 1,\ \mathcal{E} = 0`$，且事件中的 $`T_i`$ 可无条件替换为代数 Mordell–Weil 秩）：

```math
\mathbb{E}_d\!\left[W \mathbf{1}_{\{T_i \ge R\}}\right] \ll d^{\mathcal{E}} \exp\!\left\{-\frac{R}{4 g_i}\bigl(\log R + \log\log R - C\bigr)\right\}.
```

  特别地，对任意 $`0 < \varepsilon < 1/(4g_i)`$，无条件有 $`\mathbb{P}_d(\sup_{a \ge 1} \mathrm{rk}\,A_{ia}(K_a)/a \ge R) \ll \exp(-(1/(4g_i) - \varepsilon) R\log R)`$。**Corollary 1** 进一步表明：令 $`Y = \max(2, T_i)`$，对任意固定 $`\eta < 1`$（$`\delta = 0`$）或临界端点 $`\eta = 1`$（取定 $`\delta = \max(0, 6 + C + 4g_i)`$），额外乘入临界权重 $`\exp(\frac{Y}{4g_i}(\log Y + \eta\log\log Y - \delta))`$ 后混合矩仍满足 $`\ll_\eta d^{\mathcal{E}}`$。

* **Section 8（$`\mathbb{F}_3(t)`$ 超奇异归一化反例 / Supersingular obstruction）**：对任意维数 $`g \ge 1`$ 显式构造 $`\mathbb{F}_3(t)`$ 上的常值阿贝尔簇，证明若对某正函数 $`f(a)`$ 与 $`c > 0`$ 成立一致尾界 $`\ll e^{-c R\log R}`$，则必有 $`\liminf_{n \to \infty} f(2n)/(2n) \ge c g`$，严格排除一切正的次线性分母替换 $`a`$，并给出领项系数达到 $`1/g`$ 时的二阶常数下界 $`\delta \ge \log(g\log 3)`$。

---

## Lean 4.24.0 独立复现与校验摘要 / Lean 4.24.0 Verification

* **工具链**：Lean `4.24.0` + Mathlib `v4.24.0`，全部模块在干净空目录中以 `--trust=0 -DwarningAsError=true` 从源码编译。
* **规模与覆盖**：**140** 个 Lean 源文件（**10,901** 总行；**138** 个证明模块含 `Conventions.lean`、**268** 个显式定义/类型、**632** 份具名定理依赖清单、**2,055** 条独立声明与 **1,335** 条定理条目内核重放），**0** 个 `sorry` / `admit` / 自定义 `axiom` / `native_decide` / `unsafe` / 警告。
* **全局基础公理**：全部 2,055 条重放声明合集仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`。
* **算术边界说明**：Lean 形式化从双覆盖/Riemann–Roch 有限模型（`Covers`）、曲线点数/纯性/迹公式/局部谱数据（`Geometry`）、Kummer 上三角固定类（`Triangular`）及仅用于算术首项识别的 `P4` 复变量公式（`AllPlaces`）出发，在内核中**完整证明**了截面轨道重数与全线丛一致双边筛密度、精确径向积分余项与逐根上包络、素点平方迹分解与周期余不变相关指数 $`\mathcal{E}`$（含对称平方循环解释与协方差半正定）、独立模型双边对数矩误差、带重叠统计量的 Harper 风格多尺度首坏块回退（含 $`\mathcal{E} < 0`$）、Fejér 核全塔秩尾与临界端点推论、以及 $`\mathbb{F}_3(t)`$ 超奇异归一化障碍（详见论文与 [lean/README.md](lean/README.md)）。

独立复现命令（在 `lean/` 目录下，将 `LEAN_PATH` 或 `-MathlibPath` 指向已编译的 Mathlib `v4.24.0` 及其依赖库目录）：

```powershell
# PowerShell 7
pwsh -NoProfile -File ./verify.ps1 -Lean <path-to-lean.exe> -MathlibPath <mathlib-olean-dirs> -Jobs 3

# Windows PowerShell 5.1
powershell -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Lean <path-to-lean.exe> -MathlibPath <mathlib-olean-dirs> -Jobs 3
```

校验脚本自动检查全部 **145** 个文件的相对 SHA-256 清单、在临时空目录以 `--trust=0 -DwarningAsError=true` 编译全部 138 个证明模块、运行 [Check.lean](lean/Check.lean) 与 [Kernel.lean](lean/Kernel.lean) 零信任重放，并逐字节比对 [verify.log](lean/verify.log)。

---

## 协作说明 / Credits

本仓库的 17 页 A4 论文与 140 个 Lean 4.24.0 源文件（10,901 行，632 条核验证明，2,055 条内核重放声明）由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成。

*Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: a 17-page A4 preprint and 140 Lean 4.24.0 source files (10,901 lines, 632 audited proofs, 2,055 kernel-replayed declarations).*

---

## License

MIT License. See [LICENSE](LICENSE) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
