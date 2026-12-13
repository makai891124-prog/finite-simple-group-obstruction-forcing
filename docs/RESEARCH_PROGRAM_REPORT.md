# 从算术张量几何到有限单群拓扑障碍双向迫使刻刀：文献全景梳理、新度量体系、Lean 4 无条件形式化与对抗验证研究报告

> **认知边界与可复现声明 (Epistemic & Access Discipline)**
> 1. **知乎原文访问状态**：对 `https://www.zhihu.com/question/2115281658421298540` 及其 5 条关联回答的浏览器直接访问触发了知乎 `HTTP 403 -> zhihu.com/account/unhuman` 安全验证与登录墙（`安全验证 - 知乎`）。严格遵循合规与反爬虫原则，本项目**未执行任何绕过操作**；第一部分综述基于用户提供的知乎讨论摘要，并对所有涉及的**一手原始学术文献与本地 `openai/math` (`mathpy`) LaTeX 源码及 Lean 范围文档**进行了直接核验与精读。
> 2. **2026 年末 AI 数学预印本的学术地位**：OpenAI 于 2026 年 11 月 24 日与 12 月 11–12 日发布在 `openai/math` 的系列手稿（Family 379, 382–384，涉及矩阵乘法指数 $\omega=9/4$、Valiant 分层、Schanuel 猜想、$abc$ 猜想、扩展黎曼假设 ERH）以及 Anthropic 的 `VP ≠ VNP` 手稿均属于**正在接受同行评议的未审稿预印本**。本报告仅将其作为研究对象剖析，**绝不将其中任何未定论猜想作为本项目的 Lean 4 公理或无条件前置条件**；凡引用 $\gamma = 9/4$ 的 Strassen 谱点解释处，均明确标为**条件性解释**。
> 3. **三层验证边界（回应 Andrew Sutherland 语义保真准则）**：本报告严格区分 **Tier A（Lean 4.36.0 零依赖内核无条件已证）**、**Tier B（Python 第一性原理显式群表计算验证）** 与 **Tier C（经典/CFSG 外部文献定理）**，详见第四节三层边界总表。

---

## 一、知乎核心讨论线索梳理与一手原始文献交叉核验

围绕 2026 年 11 月下旬至 12 月中旬 Anthropic 与 OpenAI 相继发布的 AI 自主构造数学理论体系（知乎问题 `2115281658421298540` 及其关联高赞回答），社区讨论可系统梳理为四条主轴；我们进一步核对了 `openai/math` 仓库内一手 LaTeX 源码与 `arXiv` 原始出处，形成如下精确对照：

### 1.1 核心主线一：从欧氏张量几何到算术张量几何的“双向迫使”引擎
* **Anthropic 的 `VP ≠ VNP` 证明线索（酱紫君第一篇解读）**：借助 Volker Strassen (1988) 的**张量渐近谱 (Asymptotic Spectrum of Tensors)**，利用 Zorn 引理（等价于 Strassen–Fritz Positivstellensatz）保证谱点非显式存在，并利用 $\mathrm{CAT}(0)$ 空间（Alexandrov 非正曲率度量空间）的几何刚性将抽象谱空间逼成可计算结构；在 OpenAI 论文 `Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/references.bib` 中亦明确引用了 Claude (Anthropic) 2026 年 10 月的 crossing decomposition（Hexagon `2610.00577v1` Appendix B）以及 Bridson–Haefliger 的 $\mathrm{CAT}(0)$ 理论。
* **OpenAI 11 月 24 日九篇论文（Family 379，酱紫君第二篇解读）**：一手核心论文 *Euclidean Geometry in the Asymptotic Spectrum of Tensors* (`lean/docs/379.md` 及 `build/intro.tex`) 在**任意域 $k$（包括特征 $2$）**上将张量指标放置于实希尔伯特空间 $K$（Lean 形式化覆盖任意有限维欧氏空间），构造相容的**张量价格函数 (Tensor Price)** $H(T; x) = W(S)\log_2 F_S(T)$：
  * 两点间传输 1 比特的“导线” $\Delta_{\{u,v\}}(2)$ 代价严格等于欧氏距离 $\|u - v\|$；
  * $S$ 上共享 1 比特的对角张量 $\Delta_S(q)$ 代价被**刚性锁死**为凸包归一化平均宽度乘以 $\log_2 q$：
    $$H(\Delta_S(q)) = W(S)\log_2 q, \qquad W(S) = \sqrt{2\pi}\,\mathbb{E}_{g \sim \mathcal{N}(0,I)}\max_{s \in S}\langle g, s\rangle$$
    对平面三角形恰为半周长 $P/2$。关键意义在于：**工具核心（凸包平均宽度刚性 + 谱平坦 $\mathrm{CAT}(0)$ 空间）完全不依赖复数域 $\mathbb{C}$ 表示论，天然适用于任意特征域**。
* **OpenAI 12 月 11–12 日十二篇论文（Families 382–384，酱紫君第三篇解读）**：核心方法论 *Arithmetic Tensor Geometry* (`build/main.tex`) 提出“双误差稳定下界”（Theorem `thm:geometric-cost`，同时容忍欧氏相对范数误差 $L$ 与被 $2^q$ 整除的 $2$-进误差 $G$），配合 Adelic 乘积公式 $\sum_v n_v \log|c|_v = 0$，将 $abc$、ERH、Schanuel 三大猜想的证明骨架统一拆解为两个可独立迁移的模块：
  1. **局部自由度盈亏 / 逼出隐藏相关性**（如 Witt 坐标中的 $p$-进进位锁存、Stepanov–Bombieri 重数消失、局部 jet 同余）；
  2. **全局守恒 / 卡死自由度预算**（如 Adelic 乘积公式、Hodge 滤过比较、欧氏凸包半周长/平均宽度价格上限）。
  这正是酱紫君所言“求导的两大功能可以拆开实现”的本质——**双向迫使机制 (Bidirectional Forcing)**。

### 1.2 核心主线二：量子信息、群代码与稳定子子群投影的真实学术交叉
* **谢凝的统一视角**：指出 OpenAI 并非凭空捏造孤立理论，而是在张量代数限制（restriction）与欧氏凸几何之间架起可加性同构之桥，并与量子信息纠缠熵可加性以及 Christandl–Vrana–Zuiddam (JAMS 2023, `CVZ`) 的**量子泛函 (Quantum Functionals)** 与纠缠多面体（及 Sakabe–Doğan–Walter `arXiv:2601.21553` 对 Strassen 支撑泛函与量子泛函等价性的证明）同根同源。
* **Hymnoflight（曼彻斯特大学）线索的一手精准核验**：在精读 `Arithmetic-tensor-geometry-December-11-2026/build/main.tex` 第 7341–7396 行后，我们精确定位到其被 OpenAI 引用的核心文献与公式：
  * **X. Song & R. Cao** (*Arithmetic of qudit dimensions governs erasure correction on the Fano plane and stabilizer-state entanglement*, **`arXiv:2610.18905v2`**, 2026, Supplement S3, §1.4, Lemma 1.5, p. 23)，以及 Hamma–Ionicioiu–Zanardi (Phys. Rev. A 2005, `HIZ`)、Osthus (2024) 与 Forney–Trott (2004)。
  * 对任意阿贝尔群码 $C \le (\mathbb{Z}/d)^m$，码张量 $T_C = \sum_{c\in C}\bigotimes_{j\in J} e_{c_j}$ 跨越任意切分 $S \mid S^c$ 的矩阵秩（及等权 Schmidt 纠缠熵）满足精确的**子群投影公式**：
    $$r_{T_C}(S) = \frac{|\pi_S C|\,|\pi_{S^c} C|}{|C|}$$
    其对数作为次模函数 $f(S)=\log_2|\pi_S C|$ 的互信息，通过高斯平均 Lovász 延拓给出精确的张量价格：
    $$H_C(x) = \frac{\sqrt{2\pi}}{2}\,\mathbb{E}_g\int_{\mathbb{R}} \bigl[f(S_t) + f(J \setminus S_t) - f(J)\bigr]\,dt.$$
  * **关键分界发现（经红队审稿严格界定）**：Goursat 秩公式 $r_{T_C}(S) = |\pi_S C||\pi_{S^c} C|/|C|$ 与次模性可**无损推广至任意非阿贝尔有限群的子直群码** $C \le \prod_j G_j$（甚至任意特征域！），但**一切正规子群子直群码仍然恒满足 Ingleton 不等式**（本文 Lean 4 定理 `modular_lattice_ingleton_ineq` 无条件证明）；真正突破阿贝尔稳定子/线性熵锥的，是**非阿贝尔有限单群中的非正规子群陪集分布**（Chan–Yeung 2002; Matúš 2006; Mao–Hassibi 2009; Linden–Matúš–Ruskai–Winter 2013）以及**非平凡 2-上闭链扭曲群代数** $\mathbb{F}^\alpha[G]$！

### 1.3 核心主线三：学术溯源争议（nomomo 批评）与一手文献核实
1. **大 Witt 环与 eñe 积**：**Daniel Barsky, Ricardo Pérez-Marco & Jean-Pierre Ramis**, *A natural eñe product construction of the Big Witt ring*, **`arXiv:2606.01395`** [math.RA]（2026 年 6 月）通过多项式零点上的 eñe 积给出大 Witt 环的自然构造。在 OpenAI 12 月 11 日的 `The-abc-conjecture` 与 `ERH` 手稿中，参考文献分别引用了 **Borger (2011)** 与 **Hesselholt** 的 Witt 向量理论，但确未引用 `arXiv:2606.01395`。
2. **Bryant & Tupper 的多样性理论 (Diversity Theory)**：David Bryant & Paul Tupper 在 *Hyperconvexity and Tight Span Theory for Diversities* (Adv. Math. 2012)、*Diversities and the geometry of hypergraphs* (DMTCS 2014) 与 *Linear and sublinear diversities* (`arXiv:2412.07092v3`, 2026 年 3 月修订) 中系统研究了多点度量（多样性 $\delta(A)$）与凸包平均宽度多样性。一手核查证实：OpenAI 11 月 24 日的 `Euclidean-geometry` 参考文献中**确未引用 Bryant & Tupper**；但在 12 月 11 日的 `Arithmetic-tensor-geometry` 与 `ERH` 论文中，OpenAI **已补入 `\bibitem{BryantTupper}` 与 `\bibitem{BryantTupperLinear}`**（并在第 828–832 行明确致谢 Bryant & Tupper 指出归一化平均宽度即 mean-width diversity）。
3. **一手文献中的代数 Birkhoff / Rota–Baxter 线索**：在 `The-extended-Riemann-hypothesis` 参考文献中，OpenAI 直接引用了 **K. Ebrahimi-Fard, L. Guo & D. Kreimer (2004, `hep-th/0407082`)**（微扰 QFT 中 Spitzer 恒等式与代数 Birkhoff 分解，其在算术中经由 Rota–Baxter 代数与 Witt 向量/$\lambda$-环相衔接），从侧面印证了用户直觉捕捉到的结构同构性。

### 1.4 核心主线四：Lean 形式化验证状态与“Sutherland 语义鸿沟”
MIT 数学家 **Andrew Sutherland** 对 OpenAI 12 月 Lean 4 仓库进行了独立沙盒编译与内核检查：ERH 约 23 分钟通过，$abc$ 通过，Schanuel（Family 382，含 **5,993 个模块、1,410,020 行 Lean 4 代码**）在 192 核 AWS 沙盒上首轮导出检验通过，但完整内核重放受限于极高内存消耗。Sutherland 强调的核心准则在于：
> **Lean 内核仅验证“形式化命题 $\Rightarrow$ 形式化结论”的演绎链无误，不能自动保证形式化命题忠实等价于人类原始数学声明。**

为此，本项目引入了**红队纯数学审稿子代理 (`math-referee`)** 与 **独立 Lean 4 语义忠实度审计子代理 (`lean-auditor`)**，并针对其第一轮 `REVISE` 审稿意见完成了彻底的数学修正与代码升级（详见第六节）。

---

## 二、核心理论框架：有限单群拓扑障碍张量几何与双向迫使刻刀 (COTG)

### 2.1 三项原创思想的严格数学化与边界澄清

| 用户的原创直觉 | OpenAI 算术张量几何原型 | 本研究提出的有限单群障碍对应物 (COTG) | 严格数学边界与防过度类比说明（经红队校准） |
| :--- | :--- | :--- | :--- |
| **类重整化方法 (Renormalization)** | 次可乘张量秩的 Fekete 渐近极限 $\lim_{n\to\infty}\frac{1}{n}\log_2 R(T^{\otimes n}) = \log_2 \underline{R}(T)$ 与 Rota–Baxter / Birkhoff 分解 | 1. **Fekete 渐近秩流**（谱点 $\varphi$ 本身已具乘性，$\frac{1}{n}\log_2\varphi(T^{\otimes n}) \equiv \log_2\varphi(T)$ 是不变观测算子而非非平凡流）；<br>2. **子直商群粗粒化** $C \le G^m \mapsto \pi_S(C)$ 诱导模格伪多样性单调减缩 | 严格区分：物理 Wilsonian RG 涉及不可逆自由度积分与耦合常数的非平凡 $\beta$ 函数跑动；张量渐近谱给出的是乘性渐近不变量与子直粗粒化单调律。 |
| **工具性类数域扩张 (Instrumental Extension)** | 大 Witt 环 $W(R) \twoheadrightarrow R$：交换环上的可表自函子，锁存各素数 $p$ 进位 | **泛中心扩张 / Schur 覆盖**：$1 \to M(G) \to \widetilde{G} \xrightarrow{\pi} G \to 1$，锁存射影交换子相位 $[\tilde{g}, \tilde{h}] \in M(G)$，并在特征 $0$ 分裂域上将群代数正交分解为超选择扇区 $\mathbb{C}[\widetilde{G}] \cong \bigoplus_{\chi \in \widehat{M(G)}} \mathbb{C}^{\alpha_\chi}[G]$ | 严格区分：泛中心扩张仅在**完全群** $G=[G,G]$（特别地，**所有非阿贝尔有限单群**）范畴上具有唯一函子性；对非完全群 Schur 覆盖不唯一（如 $D_8 \not\cong Q_8$ 同为 $V_4$ 的覆盖），且正交直和分解不含 Witt 环式的跨位进位耦合。 |
| **双向迫使作为通用“数学刻刀”** | 下颚：局部 $p$-进/重数障碍逼出相关性；<br>上颚：全局 Adelic 乘积公式与凸包平均宽度封顶预算 | **下颚（局部上同调障碍）**：非平凡 $[\alpha]\in H^2(G, F^\times)$ 迫使 $\mathrm{ord}([\alpha]) \mid d_i$、$d_i \ge m \ge 2$（彻底禁止 1 维经典扇区）；且当 $[\alpha]\notin B_0(G)$（对**所有有限单群**由 Kunyavskii 2010 定理 $B_0(G)=0$ 自动成立！）时迫使严格类压缩 $r_\alpha < k(G)$；<br>**上颚（全局守恒）**：特征不整除 $|G|$ 的分裂域上满足 Plancherel 守恒 $\sum_{i=1}^{r_\alpha} d_i^2 = |G|$，并受普遍谱展宽支配 $\sigma(G,\alpha) \le \sigma(G,1)$ 钳制 | 1. **几何边界**：Bryant–Tupper 多样性的紧跨度 $T(X,\delta)$ 携带 **$L_\infty$-超凸度量**，**并非 $\mathrm{CAT}(0)$**（即便对平面单位正方形的欧氏平均宽度多样性，其紧跨度含 2 维 $\ell_\infty^2$ 矩形，测地线不唯一！）；应区分“$X$ 通过平均宽度嵌入希尔伯特/$\mathrm{CAT}(0)$ 空间”与“$T(X,\delta)$ 的内蕴 $L_\infty$ 几何”。<br>2. **正特征边界**：当 $\mathrm{char}(F) \mid |G|$ 时 Maschke/Wedderburn 与 $\sum d_i^2=|G|$ 失效（若 $F$ 非分裂域还会出现非平凡 Schur 指标 $m_F(\chi)>1$），但行列式整除下颚 $m \mid d_i$（在 $H^2(G,F^\times)$ 中）与 Goursat 切分秩在**任意特征下均无损保留**！ |

### 2.2 三套严格类比度量方法 (Analogous Metrics)

#### 度量一：正规子群模格伪多样性 $D_{\mathrm{norm}}(A)$（推广 Birkhoff 1940 与 Bryant–Tupper 多样性）与“正规 vs 非正规”Ingleton 分界定理
给定**任意有限群** $C$ 及一族正规子群 $\{N_a \trianglelefteq C\}_{a \in J}$（如子直群码 $C \le \prod_{j\in J} G_j$ 的坐标核 $N_j = \ker(\pi_j|_C)$），对非空子集 $A \subseteq J$ 令 $M(A) = \prod_{a\in A} N_a$、$K(A) = \bigcap_{a\in A} N_a$，定义**正规子群模格伪多样性**：
$$D_{\mathrm{norm}}(A) := \log_2 \frac{|M(A)|}{|K(A)|} = \log_2\bigl[M(A) : K(A)\bigr], \qquad D_{\mathrm{norm}}(\emptyset) := 0$$
及其无对数自然数版 **Jordan–Hölder 合成长度伪多样性** $D_\ell(A) := \ell(M(A)) - \ell(K(A)) \in \mathbb{N}$。这是 **Birkhoff (1940)** 模格赋值度量 $d(x,y) = v(x \vee y) - v(x \wedge y)$ 向多点子集的自然推广；一般情形下它构成 **Bryant–Tupper 伪多样性 (pseudo-diversity)**（当且仅当站点映射 $a \mapsto N_a$ 单射且赋值严格单调时满足严格公理 D1：$\delta(A)=0 \iff |A|\le 1$）。

* **定理 1A（加强 Bryant–Tupper 三角不等式 — Tier A: Lean 4 模格无条件已证 `latDiversity_strengthened_triangle` & `mulDiversity_strengthened_triangle`）**：
  对任意非空 $B \neq \emptyset$ 及任意 $A, C'$，有带重叠盈余项的加强不等式：
  $$D_{\mathrm{norm}}(A \cup C') + D_{\mathrm{norm}}(B) \;\le\; D_{\mathrm{norm}}(A \cup B) + D_{\mathrm{norm}}(B \cup C')$$
  且对二元子集精确退化为信息变差度量 $D_{\mathrm{norm}}(\{a,b\}) = H(a \mid b) + H(b \mid a)$。在 480 阶非阿贝尔纤维积群 $C_{\mathrm{fiber}} = \mathrm{SL}(2,5)^3 \times_{A_5}$ 的 6 个正规子群上，Python 对全部 $63^3 = 250,047$ 组非空三元组穷举验证无一例外（最小盈余 $= 0.0$）。

* **定理 1B（正规子群子直群码恒遵守 Ingleton 不等式 — Tier A: Lean 4 模格无条件已证 `modular_lattice_ingleton_ineq`）**：
  在**任意**模赋值格（特别地，**任意有限群——不论阿贝尔还是非阿贝尔有限单群——的正规子群格 $\mathrm{Norm}(C)$**）中，任意四元组 $a, b, c, d$ 恒满足：
  $$v(a\wedge c) + v(b\wedge c) + v(a\wedge d) + v(b\wedge d) + v(a\wedge b) \;\le\; v(a) + v(b) + v(c\wedge d) + v(a\wedge b\wedge c) + v(a\wedge b\wedge d)$$
  由此严格证明：**任何非阿贝尔子直群码（虽然其 Goursat 切分秩 $r_{T_C}(S)=|\pi_S C||\pi_{S^c} C|/|C|$ 与次模性在任意特征域均成立）都无法跳出 Ingleton 熵锥！**

* **定理 1C（非正规子群陪集分布突破 Ingleton 锥 — Tier A: Lean 4 内核端到端已证 `a7_subgroups_valid_even_and_closed` & `a7_ingleton_end_to_end_violation`）**：
  要真正超越阿贝尔/稳定子/正规子群的 Ingleton 熵锥，必须使用非阿贝尔群的**非正规子群**（Chan–Yeung 2002; Matúš 2006; Mao–Hassibi 2009）。由 Mao–Hassibi (2009) 与 Boston–Nan (2012) 知一切阶 $< 120$ 的群（含 $A_5$，我们已在全部 59 个子群上穷举确认）均满足 Ingleton；最小违背群 $S_5 \cong \mathrm{PGL}(2,5)$（120 阶）经奇偶提升 $\sigma \mapsto \sigma\cdot(5,6)^{\mathrm{sgn}(\sigma)}$ 嵌入非阿贝尔有限单群 **$A_7$（2520 阶）**后，得到四个显式非正规子群 $(H_1, H_2, H_3, H_4) \cong (S_3, F_{20}, D_8, D_8)$（共 42 个偶置换，已**全部在 Lean 4 内核无 `native_decide` 直接验证**双射性、偶性、无重、含单位元、乘法与逆元闭合及精确交阶）：
  $$\mathrm{Ing}(H_1, H_2; H_3, H_4) = \log_2 \frac{6 \cdot 20 \cdot 1 \cdot 1 \cdot 1}{2 \cdot 4 \cdot 2 \cdot 4 \cdot 2} = \log_2 \frac{120}{128} = \log_2 \frac{15}{16} \approx -0.093109\text{ bits} < 0.$$
  *(量子纠缠严谨说明)*：由强次可加性（SSA），任意 **4 体纯态**必满足 Ingleton；要将上述违背实现为量子冯诺依曼熵，须取 4 体混态（经典对角态）或 **5 体纯态** $|\Psi\rangle_{12345} = |A_7|^{-1/2}\sum_{g\in A_7}|gH_1\rangle|gH_2\rangle|gH_3\rangle|gH_4\rangle|g\rangle$ 的 4 体约化态（Linden–Matúš–Ruskai–Winter 2013），这严格超越了一切稳定子态的熵锥。

#### 度量二：Wedderburn 谱矩价格 $\Phi_\gamma(G, \alpha)$（Plancherel Rényi 熵等价形式）与双向迫使夹逼窗口
设 $G$ 为有限群，取特征不整除 $|G|$ 的分裂域 $F$（如 $F = \mathbb{C}$）与 2-上闭链 $\alpha \in Z^2(G, F^\times)$（上同调阶 $m = \mathrm{ord}([\alpha]) \ge 1$），记扭曲群代数 $F^\alpha[G] \cong \bigoplus_{i=1}^{r_\alpha} M_{d_i}(F)$ 的不可约射影维数谱为 $\{d_i\}_{i=1}^{r_\alpha}$。对任意实指数 $\gamma > 2$，无条件定义 **$\gamma$-阶 Wedderburn 谱矩价格**：
$$\Phi_\gamma(G, \alpha) := \log_2 S_\gamma(G, \alpha), \qquad S_\gamma(G, \alpha) := \sum_{i=1}^{r_\alpha} d_i^\gamma, \qquad \Delta_\gamma(G, \alpha) := \Phi_\gamma(G, \alpha) - \log_2 |G|.$$
它等价于 Plancherel 分布 $p_i = d_i^2/|G|$ 的 $p = \gamma/2$ 阶 **Rényi 熵**的精确仿射函数：
$$H_{\gamma/2}(p_{\mathrm{Planch}}) = \frac{2}{2 - \gamma}\Bigl(\Phi_\gamma(G, \alpha) - \frac{\gamma}{2}\log_2 |G|\Bigr), \qquad \lim_{\gamma \to 2^+} H_{\gamma/2} = H_{\mathrm{Planch}}(G, \alpha) = -\sum_{i=1}^{r_\alpha} p_i \log_2 p_i.$$

> **关键数学界定（红队 [C1] 修正）**：
> 1. **$\gamma = 3$ 与 $\gamma = 4$ 绝不是 Strassen 谱点！** 任意 Strassen 谱点 $\phi \in X(\mathcal{T}_F)$ 在 $\langle d, d, d \rangle$ 上必满足 $d^2 \le \phi(\langle d,d,d\rangle) \le d^\omega < d^{2.3714} < d^3 < d^4$（$S_3$ 直接违背 Strassen 限制单调性，因为 $\langle 2,2,2\rangle \le \langle 7\rangle$ 但 $2^3 = 8 > 7$）。在无条件框架中，$S_3$ 是块对角双线性体积矩，$S_4/|G|^2$ 是 Plancherel 碰撞概率/纯度（对应 Rényi-2 熵 $H_2 = -\log_2(S_4/|G|^2)$）。
> 2. **$\gamma = 9/4$ 的 Strassen 谱点解释是条件性的**：对任意 $\phi \in X(\mathcal{T}_F)$（即使非对称，由 Erdős 1946 乘性单调函数定理），$\phi(\langle d,d,d\rangle) = d^\gamma$ 对某个 $\gamma \in [2, \omega]$ 成立；但目前经同行评议的文献中已知谱点均给出 $\gamma = 2$（塌缩为常数 $\log_2|G|$），因此将 $\Phi_{9/4}$ 解释为张量 $\mathcal{T}_{G,\alpha} \cong \bigoplus \langle d_i,d_i,d_i\rangle$ 的 Strassen 欧氏三脚架谱价格**条件依赖于 OpenAI 2026 年 11 月 24 日 $\omega = 9/4$ 预印本通过同行评议**；而在本文无条件定义下，$\Phi_{9/4}$ 始终是合法的 $p = 9/8$ 阶 Plancherel Rényi 矩。

* **定理 2（双向迫使夹逼定理 — 整数幂列表级由 Lean 4 `BidirectionalForcingChisel.lean` 无条件已证；实 $\gamma > 2$ 由经典 Hölder/凸性保证）**：
  在全局 Plancherel 守恒 $\sum_{i=1}^{r_\alpha} d_i^2 = |G|$ 与局部行列式整除地板 $m \mid d_i \implies d_i \ge m$（注意：对非完全群须在 $H^2(G, F^\times)$ 中取阶，对完全群含所有有限单群有 $H^2(G, \mu_m) \hookrightarrow H^2(G, \mathbb{C}^\times)$ 单射）钳制下：
  1. **类数上限**：$r_\alpha \cdot m^2 \le |G|$（`class_count_ceiling`）；
  2. **双下颚精确层级 ($L_1 \le L_2 \le S_\gamma$)**：
     $$L_1 := |G|\,m^{\gamma - 2} \;\le\; L_2 := r_\alpha^{1 - \gamma/2}|G|^{\gamma/2} \;\le\; S_\gamma(G, \alpha)$$
     由于 $L_2 / L_1 = (|G|/(r_\alpha m^2))^{(\gamma - 2)/2} \ge 1$（`forcing_lower_L2_dominates_L1_p4`），**当 $r_\alpha$ 已知时 $L_2$ 恒支配 $L_1$**；$L_1$ 的独立价值在于**无需知道 $r_\alpha$ 的全局普遍下界**！
  3. **单纯形极点上颚**：$S_\gamma(G,\alpha) \le \bigl(|G|-(r_\alpha-1)m^2\bigr)^{\gamma/2} + (r_\alpha-1)m^\gamma$（$\gamma=4$ 已在 Lean 无条件证明 `forcing_upper_simplex_p4`）；
  4. **等维刚性与中心型塌缩**：$|G|^2 = r_\alpha S_4 \iff$ 所有 $d_i$ 相等（`forcing_cauchy_equality_iff_constant`）。当 $r_\alpha = 1$（中心型群，如 $V_4/D_8, V_4/Q_8, C_3^2/\mathrm{Heis}_3$）时 $L_1 = L_2 = S_\gamma = U_{\mathrm{simplex}}$ 精确塌缩。由 **Howlett–Isaacs 定理 (1982, CFSG)**，一切中心型群必可解，故所有非阿贝尔有限单群必有 $r_\alpha \ge 2$。（注意：仅 $r_\alpha \ge 2$ 不足以排除等维，如可解群 $2.A_4 = \mathrm{SL}(2,3)$ 有 $r_\alpha = 3$ 且等维 `[2, 2, 2]`；但在我们的全部非阿贝尔单群算例中均有非等维严格张口 $|G|^2 < r_\alpha S_4$。）
  5. **零 1 维经典泄漏与单群射影忠实性**：当 $[\alpha]\neq 1 \in H^2(G, F^\times)$ 时 $1 \notin \{d_i\}$（`chisel_forbids_one_dim_leakage`），且对简单群 $G$ 一切 $\alpha$-射影表示均射影忠实（`simple_group_projective_kernel_trivial`）。

#### 度量三：规范不变交换子通量 $\omega_\alpha$、Bogomolov 乘子与普遍谱展宽支配定理
1. **规范不变通量与 $\alpha$-正则共轭类**：对任意交换对 $gh = hg$，定义 $\omega_\alpha(g,h) := \alpha(g,h)\alpha(h,g)^{-1}$。Lean 4 已无条件证明其严格规范不变性（`commFlux_gauge_invariant`）、在单射系数扩张 $\phi: A \hookrightarrow B$ 下的非平凡保持性（`commFlux_pushforward_noncoboundary`，彻底覆盖 $\mu_2 \hookrightarrow \mathbb{C}^\times$）以及在中心扩张下与提升交换子 $[s(g), s(h)]$ 的恒等性（`commFlux_eq_lifted_commutator`）。元素 $g\in G$ 为 **$\alpha$-正则**当且仅当对**中心化子 $C_G(g)$ 内所有元素 $h$**（不限于 $g$ 的共轭类）均有 $\omega_\alpha(g, h) = 1$。
2. **Bogomolov 乘子 $B_0(G)$ 与 Kunyavskii (2010) 严格类压缩定理（红队 [C3] 关键升华）**：
   对一般有限群，非平凡 $[\alpha]\neq 1$ **并不自动保证**严格类压缩 $r_\alpha < k(G)$——精确障碍恰是 **Bogomolov 乘子**（非分歧 Brauer 群）：
   $$B_0(G) := \ker\!\left(H^2(G, \mathbb{C}^\times) \xrightarrow{\;\mathrm{res}\;} \prod_{A \le G\text{ 双循环阿贝尔}} H^2(A, \mathbb{C}^\times)\right)$$
   当且仅当 $[\alpha] \in B_0(G)$ 时全部交换对通量 $\omega_\alpha \equiv 1$ 且 $r_\alpha(G) = k(G)$（如 64 阶群或 $p^5$ 阶群）。而对于**所有非阿贝尔有限单群**，**Boris Kunyavskii (2010, *Progr. Math.* 282, 依赖 CFSG)** 证明了 **$B_0(G) = 0$**！因此，**有限单群的每一个非平凡 Schur 障碍类都必然拥有至少一对非平凡交换子通量 $\omega_\alpha(g,h) \neq 1$，从而必然触发严格类压缩 $r_\alpha(G) < k(G)$（$\kappa(G,\alpha) > 0$）**——这恰是单群障碍相较于一般 $p$-群障碍的根本优势！
3. **定理 3（普遍谱展宽支配定理 — 红队 [M5] 赠予定理，Lean 算术核 `spectral_spread_dominance_bound`）**：
   对**任意有限群** $G$ 与**任意** $[\alpha] \in H^2(G, \mathbb{C}^\times)$，扭曲扇区的谱展宽比 $\sigma(G,\alpha) := d_{\max}(G,\alpha)/d_{\min}(G,\alpha)$ **恒不超过**无扭曲扇区的展宽比 $\sigma(G, 1) = d_{\max}(G, 1)$：
   $$\sigma(G, \alpha) \;\le\; \sigma(G, 1).$$
   *五步证明*：取实现 $d_{\max}(G,\alpha), d_{\min}(G,\alpha)$ 的不可约 $\alpha$-射影表示 $\rho_{\max}, \rho_{\min}$。张量积 $\rho_{\max} \otimes \rho_{\min}^*$ 为 $G$ 的**普通（无扭曲）**表示，必含某个不可约普通成分 $\psi \in \mathrm{Irr}(G)$。由张量–Hom 伴随，$\rho_{\max}$ 是 $\psi \otimes \rho_{\min}$ 的不可约成分，故 $d_{\max}(G,\alpha) \le \dim(\psi)\,d_{\min}(G,\alpha) \le d_{\max}(G,1)\,d_{\min}(G,\alpha)$。*(注：等号在非阿贝尔可解群如 $D_8 \times V_4$ 上可达 $\sigma=2\to 2$；且不同非平凡阶之间不单调，如 $6.A_6$ 中 $m=2 \to 3 \to 6$ 时 $\sigma = 2.50 \to 5.00 \to 2.00$。)*

---

## 三、重大反直觉发现：朴素单调性证伪与 $\mathrm{PSL}(2,q)$ 二次互反符号二分定理

### 3.1 第一性原理全量计算结果表（全部由显式矩阵/置换群表直接算得，零硬编码）

| 群与 Schur 覆盖 | $|G|$ | 阶 $m$ | $r_\alpha$ | 精确不可约射影维数谱 $\{d_i\}$ | 展宽比 $d_{\max}/d_{\min}$ | $H_{\mathrm{Planch}}$ (bits) | $\Phi_{9/4}$ 及夹逼窗口 $[L_2, U]$ | $S_3$ | $S_4$ |
| :--- | ---: | :---: | :---: | :--- | ---: | ---: | :--- | ---: | ---: |
| $V_4$ ($Q_8/D_8$, 对照) | 4 | 1 | 4 | `[1, 1, 1, 1]` | 1.00 | 2.0000 | `2.0000` `[2.0000, 2.0000]` (塌缩) | 4 | 4 |
| $V_4$ ($Q_8/D_8$, 扭曲) | 4 | 2 | 1 | `[2]` | 1.00 | 0.0000 | `2.2500` `[2.2500, 2.2500]` (塌缩) | 8 | 16 |
| $C_3^2$ ($\mathrm{Heis}_3$, 对照) | 9 | 1 | 9 | `[1^9]` | 1.00 | 3.1699 | `3.1699` `[3.1699, 3.1699]` (塌缩) | 9 | 9 |
| $C_3^2$ ($\mathrm{Heis}_3$, 扭曲) | 9 | 3 | 1 | `[3]` | 1.00 | 0.0000 | `3.5662` `[3.5662, 3.5662]` (塌缩) | 27 | 81 |
| $S_4$ ($\mathrm{GL}(2,3)$, 对照) | 24 | 1 | 5 | `[1, 1, 2, 3, 3]` | 3.00 | 1.8742 | `4.9282` `[4.8678, 5.0481]` | 64 | 180 |
| $S_4$ ($\mathrm{GL}(2,3)$, 扭曲) | 24 | 2 | 3 | `[2, 2, 4]` | 2.00 | 1.2516 | `5.0063` `[4.9600, 5.0063]` | 80 | 288 |
| **$A_5 = \mathrm{PSL}(2,5)$** | 60 | 1 | 5 | `[1, 3, 3, 4, 5]` | 5.00 | 1.9543 | `6.4043` `[6.3550, 6.5943]` | 244 | 1044 |
| **$2.A_5 = \mathrm{SL}(2,5)$** | 60 | 2 | 4 | `[2, 2, 4, 6]` | **3.00** | 1.4716 | `6.4673` `[6.3953, 6.5258]` (**↑**) | **296** | **1584** |
| **$\mathrm{PSL}(2,7)=\mathrm{Aut}(\text{Fano})$** | 168 | 1 | 6 | `[1, 3, 3, 6, 7, 8]` | 8.00 | 2.0215 | `8.0681` `[7.9932, 8.2905]` | 1126 | 7956 |
| **$2.\mathrm{PSL}(2,7)=\mathrm{SL}(2,7)$** | 168 | 2 | 5 | `[4, 4, 6, 6, 8]` | **2.00** | **2.1290** | `8.0530` `[8.0261, 8.2472]` (**↓ 证伪!**) | **1072** | **7200** |
| **$\mathrm{PSL}(2,8)$ ($M=1$ 对照)** | 504 | 1 | 9 | `[1, 7, 7, 7, 7, 8, 9, 9, 9]` | 9.00 | 2.9752 | `9.7285` `[9.7032, 10.0841]` | 4072 | 33384 |
| **$A_6$ ($6.A_6$ 泛覆盖, $m=1$)** | 360 | 1 | 7 | `[1, 5, 5, 8, 8, 9, 10]` | 10.00 | 2.4416 | `9.2507` `[9.2024, 9.5378]` | 3004 | 26004 |
| **$A_6$ ($6.A_6$, $m=2$)** | 360 | 2 | 6 | `[4, 4, 8, 8, 10, 10]` | **2.50** | 2.3119 | `9.2672` `[9.2302, 9.5085]` (**↑**) | **3152** | **28704** |
| **$A_6$ ($6.A_6$, $m=3$)** | 360 | 3 | 5 | `[3, 3, 6, 9, 15]` | 5.00 | 1.5063 | `9.3731` `[9.2631, 9.4813]` (**↑**) | **4374** | **58644** |
| **$A_6$ ($6.A_6$, $m=6$)** | 360 | 6 | 4 | `[6, 6, 12, 12]` | **2.00** | 1.7219 | `9.3414` `[9.3033, 9.3924]` (**较 $m=3$ ↓!**) | **3888** | **44064** |
| **$\mathrm{PSL}(2,11)$** | 660 | 1 | 8 | `[1, 5, 5, 10, 10, 11, 12, 12]` | 12.00 | 2.6041 | `10.2141` `[10.1621, 10.5267]` | 7038 | 77364 |
| **$2.\mathrm{PSL}(2,11)=\mathrm{SL}(2,11)$** | 660 | 2 | 7 | `[6, 6, 10, 10, 10, 12, 12]` | **2.00** | **2.6537** | `10.2073` `[10.1862, 10.5056]` (**↓ 证伪!**) | **6888** | **74064** |
| **$\mathrm{PSL}(2,13)$** | 1092 | 1 | 9 | `[1, 7, 7, 12, 12, 12, 13, 14, 14]` | 14.00 | 2.8736 | `10.9969` `[10.9581, 11.3469]` | 13556 | 172404 |
| **$2.\mathrm{PSL}(2,13)=\mathrm{SL}(2,13)$** | 1092 | 2 | 8 | `[6, 6, 12, 12, 12, 14, 14, 14]` | **2.33** | 2.8152 | `11.0043` `[10.9794, 11.3310]` (**↑**) | **13848** | **180048** |

### 3.2 定理 4（$\mathrm{PSL}(2,q)$ 无穷族二次特征符号二分与 Karamata 优超定理）
对**所有奇素数幂 $q \ge 5$**（及 $q = 3, \mathrm{PSL}(2,3) \cong A_4$），取来自典范双覆盖 $\mathrm{SL}(2,q) \twoheadrightarrow \mathrm{PSL}(2,q)$ 的 2 阶上闭链 $\alpha_{\mathrm{can}} \in H^2(\mathrm{PSL}(2,q), \mathbb{C}^\times)$（注：在例外情形 $q = 9$ 时 $M(\mathrm{PSL}(2,9)) = \mathbb{Z}_6$，$\alpha_{\mathrm{can}}$ 指其唯一 2 阶子群生成元）。结合经典 Frobenius–Schur 特征标分裂（Tier C）与本文 Lean 4 精确多项式恒等式（Tier A: `psl2_mod1_*`, `psl2_mod3_*`, `psl2_quadratic_reciprocity_sign_flip`），有：

$$S_3\bigl(\mathrm{PSL}(2,q), \alpha_{\mathrm{can}}\bigr) - S_3\bigl(\mathrm{PSL}(2,q), 1\bigr) = \begin{cases} +\dfrac{3q^2 + 6q - 1}{2} > 0, & q \equiv 1 \pmod 4 \;\Longleftrightarrow\; \chi_2(-1) = (-1)^{(q-1)/2} = +1, \\[10pt] -\dfrac{3(q - 1)^2}{2} < 0, & q \equiv 3 \pmod 4 \;\Longleftrightarrow\; \chi_2(-1) = (-1)^{(q-1)/2} = -1, \end{cases}$$
$$S_4\bigl(\mathrm{PSL}(2,q), \alpha_{\mathrm{can}}\bigr) - S_4\bigl(\mathrm{PSL}(2,q), 1\bigr) = \begin{cases} +3q(q + 1)^2 > 0, & q \equiv 1 \pmod 4, \\[6pt] -3q(q - 1)^2 < 0, & q \equiv 3 \pmod 4. \end{cases}$$

**解析深化（经红队 [M4] 补强）**：
1. **环面机制与 $\mathbb{F}_q^\times$ 二次特征**：中心对合 $-I \in \mathrm{SL}(2,q)$ 对所有奇 $q$ 同时属于分裂环面 $T_s$ 与非分裂环面 $T_{ns}$；真正随 $q \bmod 4$（即 $\mathbb{F}_q^\times$ 的二次特征 / Jacobi 符号 $(-1)^{(q-1)/2}$）反转的是 **$-I$ 在哪个环面中是平方元**：当 $q \equiv 1 \pmod 4$ 时 $-I \in T_s^2$，扭曲扇区多出一个 $q+1$ 维主序列；当 $q \equiv 3 \pmod 4$ 时 $-I \in T_{ns}^2$，扭曲扇区改为吸纳 $\frac{q+1}{2}$ 维与 $q-1$ 维尖点表示，触发强烈谱均衡化。
2. **对 $q \equiv 1 \pmod 4$ 的全实指数 $\gamma > 2$ 与全 Rényi 阶优超定理**：将扭曲余谱平方补零得 $A = \bigl((q+1)^2, (\frac{q-1}{2})^2, (\frac{q-1}{2})^2, 0\bigr)$，无扭曲余谱平方为 $B = \bigl(q^2, (\frac{q+1}{2})^2, (\frac{q+1}{2})^2, 1\bigr)$。逐项部分和差 $s_1(A)-s_1(B) = 2q+1 > 0$、$s_2 = q+1 > 0$、$s_3 = 1 > 0$、$s_4 = 0$，故 **$A$ 严格优超 $B$ ($A \succ B$)**！由 **Karamata 不等式**立得：对一切 $q \equiv 1 \pmod 4$，不仅 $\gamma = 3, 4$，而且对**所有实数 $\gamma > 2$** 均有 $\Phi_\gamma(\alpha_{\mathrm{can}}) > \Phi_\gamma(1)$，且对**所有 Rényi 阶 $\alpha > 0$**（含 Shannon 熵 $H_{\mathrm{Planch}}$）均有 $H_\alpha(\alpha_{\mathrm{can}}) < H_\alpha(1)$！
3. **对 $q \equiv 3 \pmod 4$ 的 Rényi 交叉反转**：由于 $s_3(B) = s_4(B) - 1 < s_4(A) = s_3(A)$，优超在 $s_3$ 处失效，导致 Rényi 熵差 $H_\alpha(\alpha_{\mathrm{can}}) - H_\alpha(1)$ 在 $\alpha = 0$（Hartley 熵 $\log_2 r_\alpha$ 下降！）与 $\alpha = 1$（Shannon 熵 $H_{\mathrm{Planch}}$ 上升！）之间发生精确符号穿越。

![Bidirectional Forcing Pinch Windows](../figures/fig1_bidirectional_pinch.png)
![Spectral Equalization and Refutation of Naive Monotonicity](../figures/fig2_spectral_equalization_and_refutation.png)
![Four-Gear Quantized Dimension Chisel on 6.A_6](../figures/fig3_6a6_four_gear_chisel.png)

---

## 四、Lean 4.36.0 零依赖形式化验证架构与三层认知边界总表

整个形式化工程位于 [`lean/`](../lean/)（`packages: []`，无 Mathlib，56 项审查声明，0 `sorry`，0 `admit`，0 `native_decide`，0 自定义公理，全量通过 `lake build` 与 `lake env leanchecker --fresh AuditAll`）。为严格履行 Andrew Sutherland 语义忠实度准则，下表精确标注每一类结论的验证边界：

| 认知层 | 结论模块与具体内容 | 验证载体 | 明确未在 Lean 内核推导的外部前提 |
| :--- | :--- | :--- | :--- |
| **Tier A（Lean 4 内核端到端无条件已证）** | 1. 2-上闭链上同调、交换子通量规范不变性、单射系数扩张推前 $\mu_2 \hookrightarrow B$ 非上边缘性、中心扩张因子集 2-上闭链律、截面平移等价与提升交换子恒等式；<br>2. 显式 $D_8$ 与 $Q_8$ 中心扩张（`d8CentralExt`, `q8CentralExt`）及全部 5 类结构体的非空实例化；<br>3. 任意模赋值格加强 Bryant–Tupper 伪多样性三角不等式（加性 & 乘法列表版）、**普遍模格 Ingleton 不等式** (`modular_lattice_ingleton_ineq`) 与加权切分多样性；<br>4. 精确 `Nat` 列表级双向迫使夹逼定理（整数 $k\ge 2$ 及 $\gamma\in\{3,4\}$、$L_2 \ge L_1$ 层级、$r=1$ 塌缩、等维充要判据、1 维禁用）；<br>5. **端到端 Lean 内核 $A_7$ Ingleton 违背**（42 个显式偶置换双射性、偶性、子群闭合、精确交阶及 $120 < 128$）。 | [`lean/GroupCohomologyObstruction.lean`](../lean/GroupCohomologyObstruction.lean)<br>[`lean/ModularLatticeDiversity.lean`](../lean/ModularLatticeDiversity.lean)<br>[`lean/BidirectionalForcingChisel.lean`](../lean/BidirectionalForcingChisel.lean)<br>[`lean/FiniteSimpleGroupWitnesses.lean`](../lean/FiniteSimpleGroupWitnesses.lean)<br>[`lean/AuditAll.lean`](../lean/AuditAll.lean) | **无外部猜想前提**（仅依赖 Lean 核心公理子集 `{propext, Quot.sound, Classical.choice}`）。 |
| **Tier A/C 桥接（Lean 证明代数/抽象核心 + 经典定理提供实例桥梁）** | 1. `ProjectiveDetWitness` $\implies m \mid d$（`cocycle_order_divides_dim`）与单群射影核平凡性（`simple_group_projective_kernel_trivial`）；<br>2. $\mathrm{PSL}(2,q)$ 无穷族 Plancherel 守恒与三次/四次精确差多项式恒等式（`psl2_mod1_*`, `psl2_mod3_*`）；<br>3. 谱展宽支配算术核（`spectral_spread_dominance_bound`）。 | Lean 4 模块 1, 3, 4 + 经典群表示论 | 矩阵行列式乘性与齐次性、$\mathrm{Norm}(C)$ 的第二同构/Jordan–Hölder 性质、Maschke–Wedderburn 分解、$\mathrm{SL}(2,q)$ 的 Frobenius–Schur 特征标表、张量–Hom 伴随均作为经典外部桥梁输入，未在零依赖 Lean 中重证。 |
| **Tier B（Python 第一性原理计算验证 + 5 组 Lean 算术证书）** | 9 个群/泛 Schur 覆盖（含 2160 阶 $6.A_6$ 与 2184 阶 $\mathrm{SL}(2,13)$）的完整乘法表、Burnside–Dixon 特征标分解（验证特征值间隙与共同特征向量残差 $<10^{-7}$）、扭曲群代数中心维数、$S_3^3$ 精确矩阵秩、250,047 组 $D_{\mathrm{norm}}$ 三元组与 $\gamma=9/4$ 浮点夹逼窗口；Lean 中 5 条 `cert_*` 对其维数列表执行精确算术校核。 | [`python/verify_group_obstruction_metrics.py`](../python/verify_group_obstruction_metrics.py)<br>[`python/verify_6a6_and_ingleton.py`](../python/verify_6a6_and_ingleton.py)<br>[`tests/test_cotg_all.py`](../tests/test_cotg_all.py) | 依赖有限尺寸群表计算与双精度特征分解（通过整数舍入误差 $<10^{-11}$ + Plancherel + 整除性 + 残差多重硬断言保护）。 |
| **Tier C（外部经典/CFSG 定理与条件性前景）** | Howlett–Isaacs (1982, CFSG) 非中心型单群定理、Kunyavskii (2010, CFSG) $B_0(G)=0$、Karamata 优超不等式、以及 OpenAI 2026 预印本 $\omega=9/4$ 下的条件性 Strassen 谱点解释。 | 文献引用（非 Lean 公理） | OpenAI / Anthropic 2026 预印本正处同行评议阶段，严格不作为无条件前提。 |

---

## 五、面向高维空间与代数结构制造的后续研究纲领 (Research Program Roadmap)

### 阶段 I：有限单群 $H^2$ 障碍刻刀库、高秩 Lie 型剩余律与例外 Schur 乘子
1. **推广 $\mathrm{PSL}(2,q)$ 二次特征二分至高秩 Lie 型单群与交错群**：研究 $\mathrm{PSL}(n,q)$（一般 Schur 乘子阶为 $\gcd(n, q-1)$，并单列例外乘子情形 $\mathrm{PSL}(2,4), \mathrm{PSL}(2,9), \mathrm{PSL}(3,2), \mathrm{PSL}(3,4), \mathrm{PSL}(4,2)$）及双覆盖交错群 $2.A_n$（及例外 $6.A_6, 6.A_7$）的 $n$ 次剩余特征与扭曲谱矩符号/展宽塌缩规律；结合 Landazuri–Seitz–Zalesskii 极小射影维数界收紧单纯形上界 $U_{\mathrm{simplex}}$。
2. **多档 Schur 覆盖协变码与量子 $t$-设计制造**：严格区分 Song–Cao (`arXiv:2610.18905v2`) 中 $\mathrm{PSL}(2,7)$ 作为阿贝尔 Fano 平面码**位点置换对称群**的角色与本文基于非平凡 Schur 扇区构造**非阿贝尔射影协变码 / 球面 $t$-设计**的路线，利用 $6.A_6$ ($M=\mathbb{Z}_6$) 与 $12.M_{22}$ ($M=\mathbb{Z}_{12}$) 天然零 1 维泄漏的特性雕刻高维抗退相干 Hilbert 子空间。

### 阶段 II：高阶拓扑障碍升级（$H^3(G, U(1))$ Dijkgraaf–Witten 反常与非整融合范畴）
*（经红队 [C5] 修正）* 将 2-上闭链扭曲群代数 $\mathbb{C}^\alpha[G]$ 升级为带 3-上闭链 $\omega \in H^3(G, U(1))$ 的 **Drinfeld 量子双 $\mathcal{D}^\omega(G)$**（对应 $2+1$D 有限群拓扑序）。须严格注意：对任意有限群 $G$ 与任意 $\omega \in H^3(G, U(1))$，$\mathrm{Rep}(\mathcal{D}^\omega(G)) \simeq \mathcal{Z}(\mathrm{Vec}_G^\omega)$ 始终是**整模张量范畴 (integral MTC)**，每个单对象 $([g], \rho)$ 具有**整数**量子维数 $d_{([g],\rho)} = |[g]|\cdot \dim(\rho) \in \mathbb{Z}_{\ge 1}$（其中 $\rho$ 是中心化子 $C_G(g)$ 在斜积 2-上闭链 $\theta_g(\omega) \in H^2(C_G(g), U(1))$ 下的不可约射影表示），且在 $g=1$ 的电电荷扇区上 $\theta_1(\omega)=1$ 恒平凡。因此：
1. 在 $\mathcal{D}^\omega(G)$ 中，3-上闭链障碍通过**磁通扇区 $[g] \neq 1$ 上的斜积 2-上闭链 $\theta_g(\omega)$** 迫使磁通任意子的**整数量子维数**下界跃升（同时受总量子维数守恒 $\sum_{a} d_a^2 = |G|^2$ 封顶）；
2. 若需进一步构造**非整量子维数**（如 Fibonacci / Ising 任意子用于通用拓扑量子计算），则需将双向迫使刻刀从群范畴 $\mathcal{D}^\omega(G)$ 推广至**非整融合张量范畴**与量子群 $U_q(\mathfrak{g})$ 在单位根处的商范畴。

### 阶段 III：非阿贝尔紧跨度、欧氏嵌入边界与非稳定子魔法态下界
1. 严格区分正规子群伪多样性 $D_{\mathrm{norm}}$ 的 $L_\infty$-超凸紧跨度 $T(J, D_{\mathrm{norm}})$ 与欧氏平均宽度嵌入（$\mathrm{CAT}(0)$ 空间），刻画何时有限群模格伪多样性可等距实现为欧氏凸包平均宽度（即成为可输入 OpenAI 欧氏张量谱框架的合法几何放置）。
2. 利用本文已在 Lean 4 内核端到端验证的 $A_7$ Ingleton 违背 5 体纯态 $|\Psi\rangle_{12345}$，检验非阿贝尔有限单群诱导的多体张量在量子泛函（Christandl–Vrana–Zuiddam）与稳定子秩框架下是否产生严格超越阿贝尔稳定子态的新下界。

### 阶段 IV：球面 Tits 建筑的欧氏锥、仿射 Bruhat–Tits 建筑与高维非正曲率空间制造
*（经红队 [C5] 修正）* 有限 Lie 型单群的 **Tits 建筑 (Spherical Tits Buildings)** 其公寓为常正曲率 $+1$ 的球面 $S^{r-1}$，属于 **$\mathrm{CAT}(1)$ 空间**而非 $\mathrm{CAT}(0)$ 空间！要真正对接 Strassen / OpenAI 欧氏谱平坦空间与 $\mathrm{CAT}(0)$ 几何，存在两条严格路径：
1. 对有限单群的球面 Tits 建筑 $\Delta(G)$ 取**欧氏锥 (Euclidean Cone)** $C_0(\Delta(G))$——由 Berestovskii 定理，任意 $\mathrm{CAT}(1)$ 空间的欧氏锥严格是 **$\mathrm{CAT}(0)$ 空间**，其公寓即为欧氏空间 $\mathbb{R}^r$；
2. 转向局部域上代数群的**仿射 Bruhat–Tits 建筑**（天然是 $\mathrm{CAT}(0)$ 多面体复形，公寓为欧氏平坦空间）以及有限单群的 **Brown–Quillen $p$-子群复形** $\mathcal{S}_p(G)$，以 Weyl 群/局部上同调障碍构建高维非正曲率代数几何结构的自动化雕刻与 Lean 4 认证流程。

---

## 六、双子代理对抗性验证与修订闭环记录 (Adversarial Verification Log)

本项目在初版完成后并行派发了两位完全独立的对抗性子代理——**红队纯数学审稿专家 (`math-referee`, Annals/JAMS 标准)** 与 **独立 Lean 4 语义忠实度审计员 (`lean-auditor`, Sutherland 准则)**——并据其首轮 `REVISE` 报告完成了逐项彻底修订：

| 来源编号 | 对抗审查指出的核心缺陷 | 本次修订的具体工程与数学落地 |
| :--- | :--- | :--- |
| `math-referee` **[C1]** | $\gamma=3,4$ 不能是 Strassen 谱点（$d^2 \le \phi(\langle d,d,d\rangle) \le d^\omega < d^{2.3714}$），且 $\gamma=9/4$ 条件依赖未审稿 2026 预印本 | 将 $\Phi_\gamma$ 无条件重定义为 **Wedderburn $\gamma$-阶谱矩 / Plancherel Rényi 熵仿射函数**，明确排除 $\gamma=3,4$ 的谱点说法，并将 $\gamma=9/4$ 谱点联系标为条件性解释 |
| `math-referee` **[C2]** | 混淆正规子群子直群码（恒满足 Ingleton）与 $A_7$ 非正规子群陪集分布；且 4 体纯态恒满足 Ingleton | 在 [`lean/ModularLatticeDiversity.lean`](../lean/ModularLatticeDiversity.lean) 中**新增 Lean 4 无条件定理 `modular_lattice_ingleton_ineq`** 严格证明一切正规子群子直码遵守 Ingleton；严格解耦 $A_7$ 非正规陪集见证并补全 Chan–Yeung / Matúš / Mao–Hassibi / LMRW (2013) 5 体纯态说明 |
| `math-referee` **[C3]** | 漏掉 Bogomolov 乘子 $B_0(G)$ 对一般有限群 $r_\alpha < k(G)$ 的反例，且 $\alpha$-正则定义不精准 | 明确引入 $B_0(G)$ 与 **Kunyavskii (2010, CFSG) $B_0(G)=0$ 定理**，证明有限单群为何必然严格压缩类数；修正 $\alpha$-正则定义至全中心化子 $C_G(g)$ |
| `math-referee` **[C4]** & `lean-auditor` **Tier 1–2** | 1. $V_4$ 辛上闭链在 $\mu_2$ 上实为 $D_8$ 而非 $Q_8$；<br>2. $\mu_2$ vs $\mathbb{C}^\times$ 系数群陷阱；<br>3. `witness_A7` 仅验证 `120 < 128`；<br>4. 5 个 Lean 结构体缺非空实例；<br>5. 2 处 Lean 文件头文档与代码不符 | 1. 在 [`lean/FiniteSimpleGroupWitnesses.lean`](../lean/FiniteSimpleGroupWitnesses.lean) 中**同时显式构造 `d8Group`/`d8CentralExt` 与 `q8Group`/`q8CentralExt`**；<br>2. 新增 `commFlux_pushforward_noncoboundary` 与 `v4_symp_forbids_dim_one_over_any_extension` 覆盖任意 $\mu_2 \hookrightarrow B$（含 $\mathbb{C}^\times$）；<br>3. **将全部 42 个 $A_7$ 偶置换写入 Lean 4 内核完成端到端闭合与 Ingleton 违背证明**（`a7_subgroups_valid_even_and_closed`, `a7_ingleton_end_to_end_violation`）；<br>4. 实例化全部 5 个结构体 + 补证 `extensionCocycle_section_shift` + 补齐 `PSL(2,11)`/`PSL(2,13)` 证书；<br>5. 建立第四节三层认知边界总表 |
| `math-referee` **[C5]** | 阶段 II 误称 $\mathcal{D}^\omega(G)$ 含非整量子维数；阶段 IV 误称球面 Tits 建筑是 $\mathrm{CAT}(0)$ | 修正阶段 II 为整模张量范畴磁通斜积 $\theta_g(\omega)$ 迫使整数维数跃升（非整需超越 $\mathcal{D}^\omega(G)$）；修正阶段 IV 为 $\mathrm{CAT}(1)$ 球面建筑的 **$\mathrm{CAT}(0)$ 欧氏锥**及仿射 Bruhat–Tits 建筑 |
| `math-referee` **[M1–M6]** & `lean-auditor` **Tier 3** | $L_2 \ge L_1$ 冗余性、伪多样性与 Birkhoff 引用、紧跨度非 $\mathrm{CAT}(0)$、$\mathrm{PSL}(2,q)$ Karamata 优超与正特征边界、普遍谱展宽支配定理、Python 相对路径与活体单测 | 全部吸收落地：Lean 新增 `forcing_lower_L2_dominates_L1_p4`、`spectral_spread_dominance_bound`、`mulDiversity_strengthened_triangle`；报告补齐 Karamata 优超、正特征与谱展宽 5 行证明；Python 消除硬编码路径、修复 `-0.0`、加入特征向量残差检查，单测新增活体 $Q_8, \mathrm{SL}(2,5), A_7$ 闭合验证 |

### 第二轮独立对抗回归复审最终裁决

| 独立对抗子代理 | 审查标准 | 第一轮裁决 | 第二轮最终裁决 | 核心核验摘要 |
| :--- | :--- | :---: | :---: | :--- |
| **`math-referee`** (红队纯数学审稿专家) | Annals / JAMS 级反例与严谨度审稿 | `REVISE` (5 CRITICAL, 6 MAJOR) | **`PASS`** (0 CRITICAL, 0 MAJOR) | 全部 C1–C5 与 M1–M6 已逐条实质性修复并通过独立推导验证；特别确认 `modular_lattice_ingleton_ineq`、$D_8/Q_8$ 中心扩张、$\mu_2 \hookrightarrow B$ 推前、42 偶置换 $A_7$ 端到端内核证明、$\mathrm{PSL}(2,q)$ Karamata 优超与普遍谱展宽支配定理无懈可击。 |
| **`lean-auditor`** (独立 Lean 4 语义忠实度审计员) | Andrew Sutherland 语义保真准则 + 独立内核重放 | `REVISE` (语义边界过强、5 结构体未实例化、$A_7$ 仅算术检查) | **`PASS`** (56/56 声明全量通过) | 零 `sorry`/`admit`/`axiom`/`native_decide`/外部依赖；`lake build`、`lake env lean AuditAll.lean`、`lake env leanchecker --fresh AuditAll` 全量 `exit 0`；全部 8 个 Lean 结构体均有非空具体实例；`unittest` 8/8 活体+静态测试通过；三层认知验证边界与 Lean 签名完全一致。 |

完整第一轮与第二轮对抗审查档案保存于 [`results/adversarial_audit_summary.md`](../results/adversarial_audit_summary.md)。
