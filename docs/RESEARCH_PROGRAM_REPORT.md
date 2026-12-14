# 从算术张量几何到有限单群上同调障碍双向迫使刻刀：四阶段核心定理字面零公理 Lean 4.36.0 形式化、第一性原理验证与诚实学术边界报告

> **认知边界、外部数学审计致谢与可复现声明 (Epistemic, Audit & Provenance Discipline)**
> 1. **知乎原帖全文直读核验**：本报告第一部分在用户登录知乎账号的浏览器会话中**完整直读**知乎主问题 [`https://www.zhihu.com/question/2115281658421298540`](https://www.zhihu.com/question/2115281658421298540)（*如何评价OpenAI提出“算术张量几何”，解决了包括ABC、ERH、沙努尔猜想等一众难题？*，403 关注、417,216 浏览、56 条回答）及关联高赞回答原文（酱紫君 #1/#2/#3、谢凝、Hymnoflight、nomomo、上杉夏香等），并与公开手稿及 arXiv 文献完成交叉比对。
> 2. **2026 年末 AI 数学预印本的学术地位**：OpenAI 于 2026 年 11–12 月发布在 `openai/math` 的系列手稿以及 Anthropic 的 `VP ≠ VNP` 手稿均属于**正在接受同行评议的未审稿预印本**。本报告仅将其作为外部背景进行结构比较，**绝不将任何未审稿猜想作为本项目的 Lean 4 公理或无条件前置条件**；凡涉及 $\gamma = 9/4$ 的 Strassen 谱点解释处均明确标为**条件性解释**。
> 3. **字面零公理（Literal Zero-Axiom `[]`）Lean 4.36.0 验证与四层认知边界**：经外部 GPT-6.3 数学审计报告与本项目 10 代理红蓝对抗树交叉核验，本仓库 [`lean/`](../lean/) 全部 **12 个零外部依赖模块**（`ZeroAxiomCore` + Modules 1–10 + `AuditAll`，`packages: []`）已升级至纯 Martin-Löf 构造类型论：**`AuditAll.lean` 审查的 161 项声明（严格拆分为 142 项 `theorem` 定理与 19 项 `def` 结构体/上闭链非空见证），以及全库全部 688 项公开 `theorem`/`def`/`abbrev` 声明（356 `theorem` + 319 `def` + 13 `abbrev`，连同 15 `structure` + 10 `inductive` 共 713 项顶层公开声明），100% 输出 `'COTG.xxx' does not depend on any axioms`（零 `propext`、零 `Quot.sound`、零 `Classical.choice`、零 `sorry`、零 `native_decide`、零自定义公理，`lake env leanchecker --fresh AuditAll` exit 0）**。本报告严格区分 **Tier A（Lean 4.36.0 字面零公理内核已证）**、**Tier A/C 桥接（结合经典已发表定理）**、**Tier B（Python 第一性原理群表、零浮点类代数 Faddeev–LeVerrier、代数数域 $\mathbb{Q}(\sqrt{5},\zeta_3)$ 与 $\mathbb{Z}$-Smith 标准形计算）** 与 **Tier C（经典/CFSG 文献）**，并在第八节完整披露适用范围边界、反例与开放问题。完整英文学术手稿见 [`paper/cotg_v3_monograph.tex`](../paper/cotg_v3_monograph.tex) 与 [`paper/cotg_v3_monograph.pdf`](../paper/cotg_v3_monograph.pdf)。

---

## 一、知乎原帖 `2115281658421298540` 及关联五篇回答全景深度梳理

### 1.1 主问题题干与 OpenAI 12 篇手稿（约 1,200 页）形式化覆盖版图
主问题题干整理了北京时间 2026 年 12 月 13 日凌晨 2:00 `openai/math` 发布的 12 篇手稿（由 11 月 24 日的欧氏张量几何分支演化而来：一条支线导向矩阵乘法指数 $\omega = 9/4$，另一条支线升级为算术张量几何），并明确指出**哥德巴赫猜想与兰道问题仍未证明、未解决新的千禧年难题（题干转述称仅对黎曼猜想给出了更短的全新 ERH 声称证明，相关手稿仍处同行评议阶段）、未直接攻破密码学**。其 12 篇手稿的公开 Lean 形式化覆盖状态如下表（结合题干与 `mathpy/lean/docs/382-384.md` 核对）：

| # | 手稿名称（Dec 11–12, 2026） | 页数 | 公开 Comparator Lean 形式化覆盖状态 |
| :-: | :--- | ---: | :--- |
| 1 | 算术张量几何 (*Arithmetic tensor geometry*) | 104 pp. | **未覆盖**（基石一般张量下界未入公开挑战项） |
| 2 | 阿代尔比较与霍奇滤过 (*Adelic comparison for tensors and Hodge filtrations*) | 218 pp. | **未覆盖** |
| 3 | 单值化群与周期的代数关系 (*Monodromy and algebraic relations among periods*) | 125 pp. | **未覆盖** |
| 4 | 沙努尔猜想 (*Schanuel’s conjecture*) | 21 pp. | **已覆盖**（主结论，含 $e,\pi$ 等代数独立性） |
| 5 | Mumford–Tate 猜想 (*The Mumford–Tate conjecture for abelian varieties*) | 21 pp. | **未覆盖** |
| 6 | 奇数 $\zeta$ 值的代数独立性 (*Algebraic independence of odd zeta values*) | 18 pp. | **已覆盖**（含 Hoffman 基与 Zagier 维数公式） |
| 7 | Leopoldt 与 Gross–Kuz’min 猜想 | 83 pp. | **已覆盖** |
| 8 | $p$-进沙努尔猜想 (*The $p$-adic Schanuel conjecture*) | 163 pp. | **已覆盖** |
| 9 | $abc$ 猜想 (*The $abc$ conjecture*) | 82 pp. | **已覆盖**（经典与有效可计算上界） |
| 10 | Vojta 与强 Bombieri–Lang 猜想 | 113 pp. | **已覆盖**（有界次数截断高度不等式） |
| 11 | 有效 Zilber–Pink 猜想 (*Effective Zilber–Pink for mixed Shimura varieties*) | 156 pp. | **已覆盖** |
| 12 | 扩展黎曼猜想 (*The extended Riemann hypothesis for Dedekind zeta functions*) | 145 pp. | **已覆盖**（含古典 RH、GRH、Hecke/Artin $L$-函数） |

### 1.2 核心技术深析线：酱紫君三部曲（从 $\mathrm{CAT}(0)$ 非构造谱点到“求导两功能拆开”）
* **酱紫君 #1（[`answer/2108582574977308354`](https://www.zhihu.com/answer/2108582574977308354)，424 赞，评 Anthropic `VP ≠ VNP`）**：
  * **绕过代数自然证明障碍 (Algebraic Natural Proofs Barrier)**：传统几何复杂性理论（GCT）与矩阵秩方法因同时要求区分器“有用”且“可构造”而受阻。Claude 构造了多线性张量网络版 **Strassen 渐近谱**，用 **Zorn 引理**保证非构造极大谱点的存在，从而绕开可构造性壁垒。
  * **Berg–Nikolaev 拟线性化与 $\mathrm{CAT}(0)$ 二分**：谱点对数（价格函数）在变量子集上诱导满足三角不等式的伪度量，经 **Berg–Nikolaev 拟线性化条件**（四点非正曲率不等式）落入 **$\mathrm{CAT}(0)$ 空间**，强制推出几何二分：（a）*平坦情形*逼近欧氏空间，在 $K_k$ 辅助多项式平衡切分上产生容量瓶颈；（b）*收缩情形*利用收缩对偶将任意张量网络拆为树状线性组合，导出 $v^H \to v^{H-16}$ 加速压缩并嵌套触发自指对角线矛盾。最终得到跨任意域的 $m^{c(\log m)^{1/3}} = 2^{\Omega((\log m)^{4/3})}$ 下界（但对布尔电路失效，因布尔多项式在 $\{0,1\}$ 上受 $x^2 - x = 0$ 局部塌缩）。
* **酱紫君 #2（[`answer/2109010443650057731`](https://www.zhihu.com/answer/2109010443650057731)，427 赞，评 OpenAI 11 月 24 日九篇论文）**：
  * **任意域（含特征 2）的欧氏标尺与凸包平均宽度刚性**：将张量指标位点（Sites）嵌入实希尔伯特空间 $\mathcal{H}$，单比特导线 $\{u,v\}$ 标价 $\|u-v\|_2$，多点共享 1 比特 $\Delta_S(2)$ 标价刚性锁死为凸包归一化球面平均宽度 $\overline{w}(K)$（二维平面为半周长 $(a+b+c)/2$）。由于仅依赖实希尔伯特几何与 Strassen 半环公理（不依赖 $\mathbb{C}$ 表示论），**在特征 2 下完全成立**（如 $\mathrm{VF}\subsetneq\mathrm{VBP}\subsetneq\mathrm{VP}\subsetneq\mathrm{VNP}$）。
  * **$\omega = 9/4$ 的三臂星几何比值**：在对称三臂星构型（周长 $6$，共享标签凸包价 $8/3$）中，比值 $6 / (8/3) = 9/4$ 即给出矩阵乘法指数声称值 $\omega = 9/4$（并涉及强多项式线性规划与 FFT/整数乘法下界）。
* **酱紫君 #3（[`answer/2115589046521156198`](https://www.zhihu.com/answer/2115589046521156198)，889 赞，评算术张量几何）**：
  * **Strassen 谱熵推广 Shannon 熵**：谱熵 $S_\phi(X) = \log_2 \phi(X)$ 是受约束各向异性张量系统的第一性原理熵度量；当 $\sup_\phi S_\phi = \inf_\phi S_\phi$ 时退化为经典 Shannon 熵，而严格缺口 $\sup_\phi S_\phi - \inf_\phi S_\phi > 0$ 度量不可逆结构转化损耗（这一思想与本文双向迫使夹逼窗口宽度 $U_\gamma - L_\gamma$ 直接对应！）。
  * **核心洞见——“求导的两功能拆开实现”**：在函数域中，经典求导 $\frac{d}{dt}$ 同时承担（1）探测局部高重数/隐藏相关性与（2）用次数 $\deg$ 控制全局自由度。OpenAI 在 $\mathbb{Z}$ 上不再硬造单一算术导数，而是将两功能彻底拆开：
    * **全局自由度守恒模块**：由 **Strassen 谱熵 / 凸包张量价格 $H_F$ + Adèle 乘积公式 $\sum_{v\in M_K} n_v \log|x|_v = 0$** 统一卡死预算；
    * **局部相关性逼出模块（按问题特化）**：
      - *黎曼猜想 (ERH)*：引入辅助大素数 $q$ 与模 $q^m$ Frobenius 分裂，提升回 $\mathbb{Z}$ 产生线性独立性爆炸，与反例零点下 Strassen 三角谱熵的近零净增益冲突；
      - *$abc$ 猜想*：用 **Witt 向量**将加法进位锁入坐标并赋予次数/能量权重，挤出高重数素因子，迫使违例三元组压低全局谱熵、击穿 Adèle 守恒；
      - *Schanuel 猜想*（并结合酱紫君另帖对比其个人 Lean 仓库 `github.com/oovm/FormalDerivative` 中的微分形式 $\omega_i = dx_i - dy_i/y_i$）：利用路径积分、代数群 $\mathbb{G}_m \ltimes \mathbb{G}_a^s$、留数与周期估计克服变系数陷阱，额外多项式关系将触发禁戒张量退化。

### 1.3 量子信息交叉、弦论连接与社区多元视角
* **谢凝（[`answer/2115329981282783791`](https://www.zhihu.com/answer/2115329981282783791)，356 赞）**：
  * 指出 $abc$ 手稿中的张量泛函 $\mathcal{P}(T)$（$\otimes$ 可加、局部线性映射单调不增、$\mathcal{P}(I_m)=d(x,y)\log m$）与量子最大纠缠态 $|\Psi\rangle = \frac{1}{\sqrt{m}}\sum_{i=1}^m |i\rangle_A|i\rangle_B$ 的纠缠熵 $S_A = \log m$ 及全息张量网络面积律同构（与 Christandl–Vrana–Zuiddam JAMS 2023 量子泛函同脉）。
  * 指出 $\pi$ 与全体奇 $\zeta(2n+1)$ 的代数独立性直接牵动闭超弦四点树图散射振幅因子 $\mathcal{F}(s,t,u) = \prod_{x=s,t,u}\frac{\Gamma(1-\alpha' x/4)}{\Gamma(1+\alpha' x/4)}$（$s+t+u=0$），其低能展开 $\log\mathcal{F} = 2\sum_{n=1}^\infty \frac{\zeta(2n+1)}{2n+1}(\frac{\alpha'}{4})^{2n+1}(s^{2n+1}+t^{2n+1}+u^{2n+1})$ 与高阶 Feynman 积分。
* **Hymnoflight（[`answer/2115465762651509978`](https://www.zhihu.com/answer/2115465762651509978)，194 赞，曼彻斯特大学 CS 博士）**：
  * 认领其与曹睿峰博士（Dr. Ruifeng Cao）合作的论文 **X. Song & R. Cao** (*Arithmetic of qudit dimensions governs erasure correction on the Fano plane and stabilizer-state entanglement*, **`arXiv:2610.18905v2`**, 2026) 被 OpenAI *Arithmetic Tensor Geometry* 作为 **Reference `[38]`** 精准引用（Supplement S3, §1.4, Lemma 1.5, p. 23，曾遭传统期刊以“创新性不足”桌面拒稿），将 Appendix A 中阿贝尔子群码 $C \le (\mathbb{Z}/d)^m$ 的切分秩公式 $r_{T_C}(S) = |\pi_S C||\pi_{S^c} C|/|C|$ 与量子稳定子态纠缠熵直接桥接。
* **关键一针见血评注——上杉夏香（`answer/2115599100804714597`，32 赞）**：
  > **“理论基石的文章中，一次上同调都没有出现过。学数学的人应该知道这究竟意味着什么。”**
  * 这句精准切中了 OpenAI 基石论文的结构边界：其欧氏/算术张量几何本质工作在**零阶上同调（无扭曲对角张量与阿贝尔子群码）**层面上。而本项目提出的 **COTG 框架（$H^2(G, F^\times)$ Schur 乘子 + Bogomolov 乘子 $B_0(G)$ + $B_2 \to M_3$ 几何相变）** 正是从群上同调与非阿贝尔拓扑障碍维度对其完成的本质升维！
* **nomomo 溯源批评（[`answer/2115603620469151510`](https://www.zhihu.com/answer/2115603620469151510) & `2115612803121861553`，10 赞）与一手核实**：
  * 指控算术张量几何实为对 **Barsky, Pérez-Marco & Ramis (`arXiv:2606.01395`, 2026)** 大 Witt 环与 eñe 积（并引用 **Antoine-Auguste Le Blanc**, *The eñe product, the big Witt ring and the asymptotic spectrum of tensors*, **`hexagonmath.org/2612.01557v1`** 对照文章）及 **Bryant & Tupper** 多样性理论的“蒸馏换名”。
  * 一手源码核验表明：OpenAI 11 月 24 日 `Euclidean-geometry` 确未引 Bryant & Tupper，但 12 月 11 日 `Arithmetic-tensor-geometry` 与 `ERH` **已补引 `\bibitem{BryantTupper}` 与 `BryantTupperLinear`**；而 `abc`/`ERH` 引用了 Borger (2011) 与 Hesselholt 的 Witt 向量以及 Ebrahimi-Fard–Guo–Kreimer (2004, `hep-th/0407082`) 的代数 Birkhoff 分解，但确未引 `arXiv:2606.01395`。
* **其他高信息量回答（卢健龙、云易水寒、initR 0xardye、Cyborg V、巫觋、枕水、LeventAlpoge）**：
  * **独立验证细节（卢健龙 / 云易水寒）**：**Andrew Sutherland** 与 **Michael Rubinstein** 在 192 核 AWS 沙盒上运行多内核检验（含 `lean4lean`）：ERH 23 分钟全通过，$abc$ 通过（仅四项辅助任务因自动生成项存在严格比较差异），Schanuel（5,993 模块 / 141 万行）主定理通过多内核检查但部分模块内存溢出；`openai/math` 从 736 篇增至 748 篇，此前 10 月 7 日因符号错误主动撤回 3 篇（+14 处修正），说明仓库具备自纠机制，但 **Sutherland 语义鸿沟（形式化命题 $\neq$ 人类原猜想的自动保证）**仍待同行长期核验。
  * **外围数学条件推论（initR 0xardye / Cyborg V / 卢健龙）**：若上述预印本成立，则条件性地：Schanuel 结合 Macintyre–Wilkie 定理（Poonen *Sampler* Ch. 9）将推出 $(\mathbb{R},+,-,\times,/,\exp)$ 一阶理论可判定，并推导出 $\{e,\pi,\ln\pi,e^\pi,\pi^e\}$、$\pi^\pi$、$2^e$、$\ln q/\ln\pi$ 的超越性/代数独立性；ERH 结合 Hooley (1967) 将推出 Artin 原根猜想；$abc$ 的显式上界仍属“高层幂塔”，尚不可用于暴力有限搜索。同时，**巫觋**对早期 Family 003（*Quasi-RH*）的繁琐特设条件提出质疑，**枕水**对比了 **Levent Alpöge**（11 月 20 日 / 12 月 7 日与 Claude 合作的声明）与 OpenAI 的问题清单。

---

## 二、核心理论框架：有限单群拓扑障碍张量几何与双向迫使刻刀 (COTG v2.0)

### 2.1 三项原创思想的严格数学化与边界澄清

| 原创直觉 | OpenAI 算术张量几何原型 | 本研究有限单群障碍对应物 (COTG v2.0) | 严格数学边界（经双红队校准） |
| :--- | :--- | :--- | :--- |
| **类重整化方法** | 次可乘张量秩的 Fekete 渐近极限 $\lim_{n\to\infty}\frac{1}{n}\log_2 R(T^{\otimes n}) = \log_2 \underline{R}(T)$ 与 Rota–Baxter / Birkhoff 分解 | 1. **Fekete 渐近秩流**（谱点 $\varphi$ 具精确乘性，为不变观测算子）；<br>2. **子直商群粗粒化** $C \le G^m \mapsto \pi_S(C)$ 诱导模格伪多样性单调减缩 | 区分物理 Wilsonian RG 的耦合跑动与张量渐近谱的乘性渐近极限。 |
| **工具性类数域扩张** | 大 Witt 环 $W(R) \twoheadrightarrow R$（含 eñe 积进位锁存） | **泛中心扩张 / Schur 覆盖**：$1 \to M(G) \to \widetilde{G} \xrightarrow{\pi} G \to 1$，锁存射影交换子相位 $[\tilde{g},\tilde{h}]\in M(G)$，并在特征 $0$ 分裂域上正交分解 $\mathbb{C}[\widetilde{G}] \cong \bigoplus_{\chi \in \widehat{M(G)}} \mathbb{C}^{\alpha_\chi}[G]$ | 泛中心扩张仅在**完全群** $G=[G,G]$（含所有非阿贝尔有限单群）上唯一函子化；非完全群覆盖不唯一（如 $D_8 \not\cong Q_8$ 同覆盖 $V_4$）。 |
| **双向迫使作为通用“数学刻刀”** | 酱紫君 #3“求导两功能拆开”：局部 $p$-进/Witt/重数逼出相关性 + 全局谱熵/Adèle 守恒封顶 | **下颚（上同调障碍）**：非平凡 $[\alpha]\in H^2(G,F^\times)$ 迫使 $\mathrm{ord}([\alpha])\mid d_i, d_i\ge m\ge 2$（零 1 维泄漏），对所有有限单群由 Kunyavskii (2010) $B_0(G)=0$ 强制 $r_\alpha < k(G)$；<br>**上颚（全局守恒）**：$\sum d_i^2 = |G|$（$\mathrm{char}(F)\nmid |G|$ 分裂域）+ 普遍谱展宽支配 $\sigma(G,\alpha) \le \sigma(G,1)$ | 1. **正特征边界**：$\mathrm{char}(F)\mid |G|$ 时 Maschke 失效，但 $m \mid d_i$ 与 Goursat 切分秩在任意特征下保留；<br>2. **紧跨度边界**：Bryant–Tupper 紧跨度 $T(X,\delta)$ 为 $L_\infty$-超凸空间而非 $\mathrm{CAT}(0)$（单位正方形已给出反例）。 |

### 2.2 三套严格类比度量方法

#### 度量一：正规子群模格伪多样性 $D_{\mathrm{norm}}(A)$ 与“正规 vs 非正规”Ingleton 绝对分界
对任意有限群 $C$ 及一族正规子群 $\{N_a \trianglelefteq C\}_{a \in J}$，令 $M(A) = \prod_{a\in A} N_a$、$K(A) = \bigcap_{a\in A} N_a$，定义 **Birkhoff (1940) 多点模格伪多样性**：
$$D_{\mathrm{norm}}(A) := \log_2 \frac{|M(A)|}{|K(A)|}, \qquad D_\ell(A) := \ell(M(A)) - \ell(K(A)) \in \mathbb{N}$$
（严格 Bryant–Tupper 多样性当且仅当站点映射 $a \mapsto N_a$ 单射且赋值严格单调）。
* **定理 1A（加强三角不等式 — Lean 4 无条件已证 `latDiversity_strengthened_triangle` & `mulDiversity_strengthened_triangle`）**：对任意非空 $B \neq \emptyset$，$D_{\mathrm{norm}}(A \cup C') + D_{\mathrm{norm}}(B) \le D_{\mathrm{norm}}(A \cup B) + D_{\mathrm{norm}}(B \cup C')$，二元时退化为信息变差 $H(a\mid b)+H(b\mid a)$。480 阶非阿贝尔纤维积 $\mathrm{SL}(2,5)^3 \times_{A_5}$ 全部 $250,047$ 组非空三元组穷举零违背。
* **定理 1B（正规子群恒守 Ingleton 定理 — Lean 4 加性与精确乘法双版无条件已证 `modular_lattice_ingleton_ineq` & `multiplicative_normal_ingleton_ineq`）**：在任意模赋值格 / 正规子群乘法格中，任意四元组均满足
  $$|a\wedge c|\,|b\wedge c|\,|a\wedge d|\,|b\wedge d|\,|a\wedge b| \;\le\; |a|\,|b|\,|c\wedge d|\,|a\wedge b\wedge c|\,|a\wedge b\wedge d|.$$
  故**任何正规子群子直群码（哪怕取自非阿贝尔有限单群）都永远无法跳出 Ingleton 熵锥**！
* **定理 1C（非正规子群突破 Ingleton 锥 — Lean 4 内核端到端已证 42 偶置换 `a7_subgroups_valid_even_and_closed` & `a7_ingleton_end_to_end_violation`）**：在非阿贝尔有限单群 $A_7$ 中，将 Mao–Hassibi (2009) 最小违背群 $S_5$ 的四子群 $(S_3, F_{20}, D_8, D_8)$ 经偶置换奇偶提升嵌入，全部 42 个偶置换已在 Lean 4 内核（零 `native_decide`）验证双射、偶性、无重、乘法与逆元闭合及精确交阶，得 $\mathrm{Ing} = \log_2(120/128) = \log_2(15/16) \approx -0.093109\text{ bits} < 0$（对应 4 体混态或 5 体纯态 $|\Psi\rangle_{12345}$ 的约化冯诺依曼熵违背，严格超越阿贝尔稳定子态，Linden–Matúš–Ruskai–Winter 2013）。

#### 度量二：Wedderburn 谱矩价格 $\Phi_\gamma(G,\alpha)$（Plancherel Rényi 熵）与双向迫使夹逼窗口
在 $\mathrm{char}(F)\nmid |G|$ 的分裂域上，无条件定义 $\Phi_\gamma(G,\alpha) := \log_2 S_\gamma(G,\alpha)$（$S_\gamma = \sum_{i=1}^{r_\alpha} d_i^\gamma$），等价于 Plancherel Rényi 熵 $H_{\gamma/2}(p_{\mathrm{Planch}}) = \frac{2}{2-\gamma}(\Phi_\gamma - \frac{\gamma}{2}\log_2|G|)$。明确区分：**$\gamma=3,4$ 绝非 Strassen 谱点**（因 $\phi(\langle d,d,d\rangle) \le d^\omega < d^{2.3714}$），$\gamma=9/4$ 的谱点解释**条件依赖**于 OpenAI 未审稿预印本。
* **定理 2（双向迫使夹逼定理 — Lean 4 `BidirectionalForcingChisel.lean` 整数幂无条件已证）**：
  1. $r_\alpha m^2 \le |G|$（`class_count_ceiling`）；
  2. 双下颚精确层级 $L_1 = |G|m^{\gamma-2} \le L_2 = r_\alpha^{1-\gamma/2}|G|^{\gamma/2} \le S_\gamma$（`forcing_lower_L2_dominates_L1_p4`，其中 $L_1$ 是无需知道 $r_\alpha$ 的普遍地板）；
  3. 精确 Hölder $(2,3)$ 界 $|G|^3 \le r_\alpha S_3^2$ 与单纯形极点上界 $S_4 \le (|G|-(r_\alpha-1)m^2)^2 + (r_\alpha-1)m^4$；
  4. 等维刚性充要条件 $|G|^2 = r_\alpha S_4 \iff$ 所有 $d_i$ 相等（$r_\alpha=1$ 中心型精确塌缩，而 Howlett–Isaacs 1982 禁止非阿贝尔单群为中心型）；零 1 维泄漏（`chisel_forbids_one_dim_leakage`）。

#### 度量三：交换子通量 $\omega_\alpha$、Bogomolov 乘子 $B_0(G)$ 与普遍谱展宽支配定理
* 规范不变通量 $\omega_\alpha(g,h) = \alpha(g,h)\alpha(h,g)^{-1}$ 在单射系数扩张 $\phi: A\hookrightarrow B$（如 $\mu_2\hookrightarrow \mathbb{C}^\times$）下保持非平凡性（Lean 4 `commFlux_pushforward_noncoboundary`），并在中心扩张下精确等于提升交换子 $[s(g), s(h)]$。
* 一般有限群的 $[\alpha]\neq 1$ 若落入 **Bogomolov 乘子 $B_0(G)$** 则有 $\omega_\alpha \equiv 1$ 与 $r_\alpha(G)=k(G)$（零压缩）；但对**一切非阿贝尔有限单群**，**Kunyavskii (2010, CFSG)** 证明 $B_0(G)=0$，故每个非平凡 Schur 障碍必强制严格类压缩 $r_\alpha(G) < k(G)$！
* **普遍谱展宽支配定理**：对任意有限群与任意 2-上闭链，$\sigma(G,\alpha) := d_{\max}(G,\alpha)/d_{\min}(G,\alpha) \le \sigma(G,1) = d_{\max}(G,1)$（5 行证明：$\rho_{\max}\otimes\rho_{\min}^*$ 含普通不可约成分 $\psi$，由张量–Hom 伴随得 $d_{\max}(\alpha) \le \dim(\psi)\,d_{\min}(\alpha)$；Lean 算术核 `spectral_spread_dominance_bound`）。

### 2.3 【v2.0 新增突破】回应上杉夏香与 Berg–Nikolaev $\mathrm{CAT}(0)$ 几何：Schur 覆盖诱导的“欧氏平坦 ($B_2$) $\longrightarrow$ 分支非欧 $\mathrm{CAT}(0)$ ($M_3$)”几何相变定理

直接呼应知乎中酱紫君 #1 对 **Berg–Nikolaev $\mathrm{CAT}(0)$ 拟线性化**与 OpenAI `intro.tex` L118 **Hamming 正方形四点违背**的剖析，以及上杉夏香关于“基石论文零上同调”的锐评，我们在新模块 [`lean/Cat0NegativeTypeObstruction.lean`](../lean/Cat0NegativeTypeObstruction.lean) 中无条件证明了如下完整的几何相变链：

1. **原始 Birkhoff 度量在布尔正方形上违背 Berg–Nikolaev（`birkhoff_square_violates_berg_nikolaev`）**：在 4 元布尔格 $B_2 \cong \mathrm{Norm}(C_2\times C_3) \cong \mathrm{Norm}(A_5\times A_5)$ 上（注：$\mathrm{Norm}(C_2\times C_2) \cong M_3$ 含 3 个 2 阶子群共 5 个元素，不能与 4 元 $B_2$ 混同！），原始度量 $d(x,y) = v(x\vee y)-v(x\wedge y)$ 在四角处满足 $d(00,11)^2 + d(10,01)^2 = 8 > 4 = d(00,01)^2 + d(10,11)^2 + 2 d(00,10)d(11,01)$，精确复现 Hamming 方块四点障碍。
2. **平方根弦长度量 $\sqrt{d}$ 在 $\mathbb{Z}^n$ 上恒守 Berg–Nikolaev 与 Schoenberg 负型（`int_euclid_obeys_berg_nikolaev_sq`, `schoenberg_negative_type_universal`）**：对任意 $\mathbb{Z}^n$ 与任意零和整数权向量 $\sum c_i = 0$，恒有 $\sum_{i,j} c_i c_j \|p_i - p_j\|^2 = -2\|\sum c_i p_i\|^2 \le 0$，且任意四点严格满足平方版 Berg–Nikolaev $\mathrm{CAT}(0)$ 不等式（实希尔伯特空间 $\mathcal{H}$ 由同形经典实内积恒等式 Schoenberg 1938 保证）。
3. **非阿贝尔有限单群直积的布尔正规子群刚性（`nonabelian_simple_direct_product_normal_classification`）**：对**任意两个非阿贝尔单群** $S_1, S_2$（即便同构如 $A_5 \times A_5$，因中心平凡故对角子群不正规！），我们无条件（零公理）证明 $S_1 \times S_2$ 的**每一个正规子群**只能是 $\{1\}, S_1\times\{1\}, \{1\}\times S_2, S_1\times S_2$ 之一！故 $\mathrm{Norm}(S_1\times S_2) \cong B_2$ 恒为分配布尔格，其平方根多样性 $\sqrt{D_{\mathrm{norm}}}$ **精确等距嵌入二维欧氏平坦空间 $\mathbb{R}^2$**（在 Jordan–Hölder 长度 $v_\ell \in \{0,1,2\}$ 下中心化 Gram 特征值为 $[0, 0, 1, 1] \ge 0$；采用 $D_{\mathrm{norm}} = \log_2|\cdot|$ 仅整体缩放正常数因子 $\log_2 60$，Gram 特征值为 $[0, 0, \log_2 60, \log_2 60] \ge 0$，仍为欧氏正方形）。
4. **Schur 覆盖提升触发“欧氏平坦 $\to$ 分支非欧 $\mathrm{CAT}(0)$”几何相变（`diamond_M3_violates_schoenberg_negative_type`, `diamond_M3_no_euclidean_sqrt_embedding`）**：一旦对 $A_5 \times A_5$ 施加 **Schur 覆盖提升** $\mathrm{SL}(2,5) \times \mathrm{SL}(2,5)$（阶 $14{,}400$），完整正规子群格 $\mathrm{Norm}(\mathrm{SL}(2,5)^2)$ 共有 **10 个正规子群**（阶为 `[1, 2, 2, 2, 4, 120, 120, 240, 240, 14400]`，中心化 Schoenberg Gram 矩阵 Sylvester 惯性指数为 $(n_+,n_-,n_0)=(5,1,4)$，整体精确等距嵌入分支 $\mathrm{CAT}(0)$ 乘积空间 $\mathbb{R}^2 \times (\mathbb{R}\times T_3)$）；其中心 $C_2 \times C_2$ 中的 **5 个中心正规子群** $\{\bot, Z_{\mathrm{left}}, Z_{\mathrm{right}}, Z_{\mathrm{diag}}, \top\}$ 构成 $\mathrm{Norm}(\mathrm{SL}(2,5)^2)$ 的**精确等距子格** $M_3$（Sylvester 惯性指数 $(3,1,1)$，精确等距嵌入 3 页开书 $\mathbb{R}\times T_3$）！对零和整数权 $c = (-3, 2, 2, 2, -3)$，Schoenberg 二次型给出精确正障碍：
   $$\sum_{i,j \in M_3} c_i c_j\, d_{M_3}(i, j) = \mathbf{+12 \;>\; 0}$$
   * **欧氏/Hilbert 平坦空间彻底封死**：Lean 4 内核无条件证毕对**任意正整数尺度因子 `scale > 0`**（从而通过通分 `scale = D^2 > 0` 覆盖全部**有理欧氏空间 $\mathbb{Q}^n$**），$(M_3, \sqrt{d_{M_3}})$ 均不可能等距嵌入 $\mathbb{Z}^n$；结合经典实内积 Schoenberg 负型定理（1938）与 Python 精确中心化 Gram 特征值 $[-0.2, 0, 1, 1, 1]$（**Lorentz 符号 $(3, 1, 1)$，$\lambda_{\min} = -1/5 < 0$**），整个正规子群格 $(\mathrm{Norm}(\mathrm{SL}(2,5)^2), \sqrt{D_{\mathrm{norm}}})$ **严格逃离 OpenAI 的一切欧氏/实希尔伯特平坦空间 $\mathcal{H}$**！
   * **仍落入分支非欧 $\mathrm{CAT}(0)$ 开书空间 $\mathbb{R} \times T_3$（精确揭示 OpenAI 与 Anthropic 几何工具的根本鸿沟）**：令人惊叹的是，$(M_3, \sqrt{d_{M_3}})$ 的全部 $5^4 = 625$ 个四元组**全部严格满足 4 点 Berg–Nikolaev $\mathrm{CAT}(0)$ 不等式**，并且通过将 $\bot = (-\frac{\sqrt{2}}{2}, O)$、$\top = (+\frac{\sqrt{2}}{2}, O)$、$a_k = (0, v_k)$（其中 $T_3$ 为三叉度量树，$d_{T_3}(O, v_k)=\frac{\sqrt{2}}{2}, d_{T_3}(v_j, v_k)=\sqrt{2}$）放置于 3 页开书空间 $Y = \mathbb{R} \times T_3$（由 Reshetnyak 粘合定理 / Bridson–Haefliger II.11.1 无条件为**分支非欧 $\mathrm{CAT}(0)$ 空间**），可实现**全局精确等距嵌入**（数值最大误差 $<10^{-15}$）！
   * **深刻结论**：Schur 乘子 $M(A_5)=\mathbb{Z}_2$ 的上同调提升触发了从**欧氏平坦 $\mathbb{R}^2$**（5 点 Schoenberg 负型，OpenAI 欧氏张量几何域）到**分支非欧 $\mathrm{CAT}(0)$ 开书 $\mathbb{R}\times T_3$**（仅满足 4 点 Berg–Nikolaev，落入 Anthropic 分支 $\mathrm{CAT}(0)$ 域）的精确几何相变！

![Euclidean Flat B_2 to Branched Non-Euclidean CAT(0) Open Book M_3 Phase Transition](../figures/fig4_cat0_b2_to_m3_obstruction.png)

---

## 三、第一性原理有限单群实验结果与 $\mathrm{PSL}(2,q)$ 二次特征符号二分定理

### 3.1 第一性原理全量计算表（全部由显式矩阵/置换乘法表直接算得，零硬编码）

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

### 3.2 定理 4（$\mathrm{PSL}(2,q)$ 无穷族二次特征符号二分与 Karamata 优超）
对所有奇素数幂 $q \ge 5$（及 $q=3, A_4$）与典范双覆盖上闭链 $\alpha_{\mathrm{can}}$（$q=9$ 时为 $M(A_6)=\mathbb{Z}_6$ 唯一 2 阶元），由经典 Frobenius–Schur 特征标分裂（Tier C）与本文 Lean 4 精确多项式恒等式（Tier A: `psl2_mod1_*`, `psl2_mod3_*`, `psl2_quadratic_reciprocity_sign_flip`）：

$$S_3(\mathrm{PSL}(2,q), \alpha_{\mathrm{can}}) - S_3(\mathrm{PSL}(2,q), 1) = \begin{cases} +\dfrac{3q^2 + 6q - 1}{2} > 0, & q \equiv 1 \pmod 4 \;\Longleftrightarrow\; \chi_2(-1) = (-1)^{(q-1)/2} = +1, \\[10pt] -\dfrac{3(q - 1)^2}{2} < 0, & q \equiv 3 \pmod 4 \;\Longleftrightarrow\; \chi_2(-1) = (-1)^{(q-1)/2} = -1, \end{cases}$$
$$S_4(\mathrm{PSL}(2,q), \alpha_{\mathrm{can}}) - S_4(\mathrm{PSL}(2,q), 1) = \begin{cases} +3q(q + 1)^2 > 0, & q \equiv 1 \pmod 4, \\[6pt] -3q(q - 1)^2 < 0, & q \equiv 3 \pmod 4. \end{cases}$$

当 $q \equiv 1 \pmod 4$ 时，$-I \in T_s^2$ 且补零扭曲余谱平方严格优超无扭曲余谱平方（$A \succ B$），由 **Karamata 不等式**对**所有实数 $\gamma > 2$** 均有 $\Phi_\gamma(\alpha_{\mathrm{can}}) > \Phi_\gamma(1)$、对**所有 Rényi 阶 $\alpha > 0$** 均有 $H_\alpha(\alpha_{\mathrm{can}}) < H_\alpha(1)$；当 $q \equiv 3 \pmod 4$ 时，$-I \in T_{ns}^2$，优超在 $s_3$ 处失效，导致 Rényi 熵差在 $\alpha=0$（$\log_2 r_\alpha$ 下降）与 $\alpha=1$（$H_{\mathrm{Planch}}$ 上升）之间发生符号穿越。

![Bidirectional Forcing Pinch Windows](../figures/fig1_bidirectional_pinch.png)
![Spectral Equalization and Refutation of Naive Monotonicity](../figures/fig2_spectral_equalization_and_refutation.png)
![Four-Gear Quantized Dimension Chisel on 6.A_6](../figures/fig3_6a6_four_gear_chisel.png)

---

## 四、基础层（Modules 1–5）历史 v2.0 架构与认知边界总表（已于第七、八节扩展至 12 模块 161 项字面零公理声明）

历史 v2.0 基础层覆盖 Modules 1–5 的 70 项审查声明（覆盖全部 **9 类基础结构体**的非空实例）；在当前最终版本中，[`lean/`](../lean/) 已扩展并重构为 **12 个零依赖模块（`packages: []`，无 Mathlib，161 项 `AuditAll.lean` 审查声明：142 `theorem` + 19 `def`，全库 688/688 项公开声明 100% 字面零公理 `[]`，0 `sorry`，0 `admit`，0 `native_decide`，全量通过 `lake build` 与 `lake env leanchecker --fresh AuditAll`）**。下表记录基础层 Modules 1–5 的认知分层结构（Stage I–IV 与 Module 10 详见第七、八节）：

| 认知层 | 结论模块与具体内容 | 验证载体 | 明确未在 Lean 内核推导的外部前提 |
| :--- | :--- | :--- | :--- |
| **Tier A（Lean 4 内核端到端无条件已证）** | 1. 2-上闭链上同调、交换子通量规范不变性、单射系数推前 $\mu_2 \hookrightarrow B$、中心扩张 2-上闭链律、截面平移等价与提升交换子恒等式；显式 $D_8$ & $Q_8$ 中心扩张与全部 **9 类结构体**非空实例（含 `mu2ToV4Hom`）；<br>2. 任意模赋值格加强 Bryant–Tupper 伪多样性三角不等式（加性 & 乘法列表版）、**普遍模格加性 & 精确乘法 Ingleton 定理**（`modular_lattice_ingleton_ineq`, `multiplicative_normal_ingleton_ineq`）与加权切分多样性；<br>3. 精确 `Nat` 列表级双向迫使夹逼定理（整数 $k\ge 2$, $\gamma\in\{3,4\}$, $L_2\ge L_1$, $r=1$ 塌缩，等维充要判据，零 1 维泄漏）；<br>4. **Berg–Nikolaev 与 Schoenberg 负型障碍体系**：$B_2$ 原始 Birkhoff 度量违背 Berg–Nikolaev ($8>4$)、$\mathbb{Z}^n$ 普遍平方版 Berg–Nikolaev 与 Schoenberg 负型定理、$M_3$ 钻石 $+12 > 0$ 见证及对**任意正整数尺度 `scale > 0` 的 $\mathbb{Z}^n$（即全部有理欧氏空间 $\mathbb{Q}^n$）不可等距嵌入定理**，以及**非阿贝尔单群直积正规子群布尔刚性定理**（`nonabelian_simple_direct_product_normal_classification`）；<br>5. **端到端 Lean 内核 $A_7$ Ingleton 违背**（42 个显式偶置换双射、偶性、子群闭合、精确交阶及 $120 < 128$）。 | [`lean/GroupCohomologyObstruction.lean`](../lean/GroupCohomologyObstruction.lean)<br>[`lean/ModularLatticeDiversity.lean`](../lean/ModularLatticeDiversity.lean)<br>[`lean/BidirectionalForcingChisel.lean`](../lean/BidirectionalForcingChisel.lean)<br>[`lean/Cat0NegativeTypeObstruction.lean`](../lean/Cat0NegativeTypeObstruction.lean)<br>[`lean/FiniteSimpleGroupWitnesses.lean`](../lean/FiniteSimpleGroupWitnesses.lean)<br>[`lean/AuditAll.lean`](../lean/AuditAll.lean) | **无外部猜想前提**（历史 v2.0 版本曾使用 Lean 核心公理子集 `{propext, Quot.sound, Classical.choice}`；**在最新字面零公理升级中已全部 100% 消除为 `[]`**，详见上文第零节与 `results/lean4_build_and_axioms.txt`）。 |
| **Tier A/C 桥接** | `ProjectiveDetWitness` $\implies m \mid d$、单群射影核平凡性、$\mathrm{PSL}(2,q)$ 无穷族 Plancherel/三次/四次多项式恒等式、谱展宽支配算术核；由 Lean 的 $\mathbb{Z}^n/\mathbb{Q}^n$ 不可嵌入向**任意实欧氏/希尔伯特空间 $\mathbb{R}^n, \mathcal{H}$** 推广（借助同形实内积 Schoenberg 负型恒等式，Schoenberg 1938）以及 $(M_3,\sqrt{d}) \hookrightarrow \mathbb{R}\times T_3$ 分支 $\mathrm{CAT}(0)$ 开书嵌入（Reshetnyak 粘合定理，Bridson–Haefliger II.11.1）。 | Lean 模块 1, 3, 4, 5 + 经典群表示论 / 度量几何 | 矩阵行列式乘性/齐次性、$\mathrm{Norm}(C)$ 第二同构与 Jordan–Hölder 定理、Maschke–Wedderburn 分解、$\mathrm{SL}(2,q)$ Frobenius–Schur 表、张量–Hom 伴随、实 Schoenberg 定理 (1938) 与 Reshetnyak 粘合定理为经典外部桥梁。 |
| **Tier B（Python 第一性原理计算 + 5 条 Lean 算术证书）** | 9 个群/泛 Schur 覆盖（含 2160 阶 $6.A_6$ 与 2184 阶 $\mathrm{SL}(2,13)$）乘法表与 Burnside–Dixon 分解（特征值间隙与共同特征向量残差 $<10^{-7}$）、$A_5^2 \leftarrow \mathrm{SL}(2,5)^2$ 的 $B_2 \to M_3$ 实 Gram 谱相变（$\lambda_{\min} = -0.2$）、$(M_3,\sqrt{d})$ 全部 625 个四元组 Berg–Nikolaev 零违背与 $\mathbb{R}\times T_3$ 开书全局等距核验（误差 $<10^{-15}$）、250,047 组 $D_{\mathrm{norm}}$ 三元组与 $S_3^3$ 精确矩阵秩；Lean `cert_*` 对维数列表执行精确算术校核。 | [`python/verify_group_obstruction_metrics.py`](../python/verify_group_obstruction_metrics.py)<br>[`python/verify_6a6_and_ingleton.py`](../python/verify_6a6_and_ingleton.py)<br>[`python/verify_cat0_m3_transition.py`](../python/verify_cat0_m3_transition.py)<br>[`tests/test_cotg_all.py`](../tests/test_cotg_all.py) | 有限群表显式计算 + 双精度特征分解（受多重整数/Plancherel/整除/残差硬断言保护）。 |
| **Tier C（外部经典/CFSG 与条件性前景）** | Howlett–Isaacs (1982, CFSG)、Kunyavskii (2010, CFSG) $B_0(G)=0$、Karamata 优超不等式、以及 OpenAI 2026 预印本 $\omega=9/4$ 下的条件性 Strassen 谱点解释。 | 文献引用（非 Lean 公理） | OpenAI / Anthropic 2026 预印本正处同行评议，不作为无条件前提。 |

---

## 五、面向高维空间与代数结构制造的后续研究纲领

1. **阶段 I（高秩 Lie 型剩余律、例外 Schur 乘子与协变码制造）**：将 $\mathrm{PSL}(2,q)$ 二次特征二分推广至 $\mathrm{PSL}(n,q)$（含例外乘子 $\mathrm{PSL}(2,4), \mathrm{PSL}(2,9), \mathrm{PSL}(3,2), \mathrm{PSL}(3,4), \mathrm{PSL}(4,2)$）与双覆盖 $2.A_n$（及 $6.A_6, 6.A_7$）；结合 Landazuri–Seitz–Zalesskii 界收紧单纯形上界；利用 $6.A_6$ ($M=\mathbb{Z}_6$) 与 $12.M_{22}$ ($M=\mathbb{Z}_{12}$) 的零 1 维泄漏特性构造高维射影协变码与球面 $t$-设计（严格区别于 Song–Cao `arXiv:2610.18905v2` 中 $\mathrm{PSL}(2,7)$ 作为阿贝尔 Fano 码位点置换对称群的角色）。
2. **阶段 II（$H^3(G, U(1))$ Dijkgraaf–Witten 反常与非整融合范畴）**：在整模张量范畴 $\mathrm{Rep}(\mathcal{D}^\omega(G))$ 中，利用磁通扇区 $[g]\neq 1$ 上的斜积 2-上闭链 $\theta_g(\omega)\in H^2(C_G(g), U(1))$ 迫使磁通任意子的**整数**量子维数 $|[g]|\cdot \dim(\rho)$ 下界跃升（受总量子维数守恒 $\sum d_a^2 = |G|^2$ 封顶，电扇区 $\theta_1(\omega)=1$ 恒平凡）；并进一步向非整融合张量范畴（$U_q(\mathfrak{g})$ 商范畴）拓展以雕刻非整量子维数任意子。
3. **阶段 III（非阿贝尔 $M_3$ 障碍与非稳定子魔法态下界）**：系统分类有限群正规子群格与子空间格的 Schoenberg 负型障碍指数（由 $B_2 \to M_3$ 推广至高维 Schur 覆盖乘积 $\widetilde{S_1}\times\cdots\times\widetilde{S_n}$ 与 $\mathcal{L}(\mathbb{F}_q^n)$ 的不定 Sylvester 惯性指数计数），并基于本文 Lean 内核认证的 $A_7$ 5 体纯态 $|\Psi\rangle_{12345}$ 探索超越阿贝尔稳定子态的新非稳定子秩下界。
4. **阶段 IV（$\mathrm{CAT}(1)$ 球面 Tits 建筑的 $\mathrm{CAT}(0)$ 欧氏锥与仿射 Bruhat–Tits 建筑）**：通过 Berestovskii 定理对有限单群的球面 Tits 建筑（$\mathrm{CAT}(1)$）取**$\mathrm{CAT}(0)$ 欧氏锥** $C_0(\Delta(G))$，以及转向局部域上的**$\mathrm{CAT}(0)$ 仿射 Bruhat–Tits 建筑**与 Brown/Quillen/Bouc $p$-子群偏序集复形（$\mathcal{S}_p(G), \mathcal{A}_p(G), \mathcal{B}_p(G)$），实现高维非正曲率代数几何空间的对称性驱动雕刻与 Lean 4 认证。

---

## 六、多轮双子代理对抗性验证与修订闭环记录

本项目经历了**第一轮 `REVISE` $\to$ 彻底重构 $\to$ 第二轮双 `PASS` $\to$ v2.0 知乎全文直读与 $\mathrm{CAT}(0)$ $B_2\to M_3$ 升级 $\to$ 第三轮终审**的完整红队攻防闭环：
- **Round 1 $\to$ Round 2**：两位独立子代理（`math-referee` 与 `lean-auditor`）精准捕获了 5 项 CRITICAL（C1–C5：$\gamma=3,4$ 非谱点、正规子群恒守 Ingleton、Bogomolov 乘子 $B_0(G)$、$D_8/Q_8$ 与 $\mu_2\hookrightarrow\mathbb{C}^\times$ 及 $A_7$ 端到端证明、$\mathcal{D}^\omega(G)$ 整性与球面 Tits 建筑 $\mathrm{CAT}(1)$）与 6 项 MAJOR（M1–M6），全部逐条实质性修复并在 Round 2 获得双全票 **`PASS`**。
- **v2.0 升级（知乎全文直读驱动 + Round 3 精修）**：新增 [`lean/Cat0NegativeTypeObstruction.lean`](../lean/Cat0NegativeTypeObstruction.lean)（12 条 Berg–Nikolaev / Schoenberg 负型与非阿贝尔单群直积布尔刚性定理，含任意正整数尺度 `scale > 0` 覆盖全部 $\mathbb{Q}^n$ 的不可嵌入定理）、`multiplicative_normal_ingleton_ineq`、`mu2ToV4Hom`（9/9 结构体全非空实例化）、[`python/verify_cat0_m3_transition.py`](../python/verify_cat0_m3_transition.py)（含 $(M_3,\sqrt{d})$ 全部 625 四元组 Berg–Nikolaev 零违背与 3 页分支 $\mathrm{CAT}(0)$ 开书 $\mathbb{R}\times T_3$ 全局等距验证）及 [fig4](../figures/fig4_cat0_b2_to_m3_obstruction.png)，全量升级至 6 模块 **70 项** Lean 4 审查声明与 **9/9** 活体+静态测试。

- **Round 3 终审裁决（双全票 `PASS`）**：针对 v2.0 新增的 $\mathrm{CAT}(0)$ / Schoenberg 模块，两位子代理在 Round 3 初审中独立同时捕获了两项极具深度的核心精化点：（1）显式构造 $(M_3, \sqrt{d_{M_3}}) \hookrightarrow \mathbb{R} \times T_3$（3 页分支 $\mathrm{CAT}(0)$ 开书空间）全局等距嵌入，将几何相变精准升维为 **“欧氏平坦 ($B_2\hookrightarrow\mathbb{R}^2$) $\to$ 分支非欧 $\mathrm{CAT}(0)$ 开书 ($M_3\hookrightarrow\mathbb{R}\times T_3$, $\not\hookrightarrow\mathcal{H}$)”**，直接刻画 OpenAI 与 Anthropic 几何工具的本质鸿沟；（2）将 Lean 不可嵌入定理推广至任意正整数尺度 `scale > 0`（无条件排除所有有理欧氏空间 $\mathbb{Q}^n$）并明确 $\mathbb{Z}^n/\mathbb{Q}^n \to \mathbb{R}^n/\mathcal{H}$ 的 Tier A/C 桥接边界，同时补齐第 9 类结构体非空实例 `mu2ToV4Hom`（全量 70 项审查声明）。全部修正后，两位子代理在 Round 3 终审中均签发无条件 **`PASS`**（0 CRITICAL / 0 MAJOR / 0 MINOR，70/70 声明逐字节匹配 `leanchecker --fresh AuditAll`，9/9 活体+静态测试通过）。

---

## 七、四阶段核心研究路线实现（Stage I–IV）与字面零公理升级（12 模块 · 161 项审查声明：142 `theorem` + 19 `def`）

经过外部 GPT-6.3 数学审计与本项目多子代理红蓝对抗树交叉核验，仓库完成了第五节四条研究主线的核心定理形式化与边界勘定，零依赖 Lean 4.36.0 工程升级为 **12 个模块、161 项 `AuditAll.lean` 审查声明（142 项 `theorem` + 19 项 `def`，全库 688/688 项公开 `theorem`/`def`/`abbrev` 声明 100% 字面零公理 `[]`）**。

### 7.1 阶段 I（Module 6: `lean/HigherRankAndDesigns.lean` — 16 项零公理声明）：秩 2 Ennola 符号二分、LSZ 单调夹逼与 $\mathbb{Q}(\sqrt{5},\zeta_3)$ 精确射影 $t$-设计
1. **秩 2 $A_2$ vs. ${}^2A_2$ Ennola 符号二分定理（Tier A 零公理: `ennolaRank2Poly_factored_eq_expanded_and_scaled`, `rank2_ennola_quartic_sign_flip`, `psl3_plancherel_conserved`, `psu3_plancherel_conserved`）**：
   对一般阶-3 中心覆盖 $\mathrm{SL}(3,q)\to\mathrm{PSL}(3,q)$（$q\equiv 1\pmod 3$）与 $\mathrm{SU}(3,q)\to\mathrm{PSU}(3,q)$（$q\equiv 2\pmod 3$），Lean 4 字面零公理证毕 Plancherel 守恒（$\Delta S_2 = 0$）以及 **11 次**精确因式分解 Ennola 对偶多项式（修正早期文稿打印误植，与 Lean 内核 `psl3QuarticPoly q = 81 ΔS_4 = 9 P_{A_2}(q)` 单一真源严格对齐）：
   $$P_{A_2}(q) := 9\Delta S_4(\mathrm{PSL}(3,q)) = 8q(q+1)^2(q^2+q+1)^2(4q^4-6q^3+7q^2-6q+4) = 8q\bigl(4q^{10}+10q^9+15q^8+14q^7+8q^6+6q^5+8q^4+14q^3+15q^2+10q+4\bigr),$$
   $$9\Delta S_4(\mathrm{PSU}(3,q)) = P_{A_2}(-q),$$
   经精确正系数 Taylor 移位证毕对一切 $q_1\ge 1$ 恒有 $P_{A_2}(q_1) > 0$、对一切 $q_2\ge 2$ 恒有 $P_{A_2}(-q_2) < 0$。同时明确披露边界：（a）$\mathrm{PSL}(3,4)$ 具有例外 Schur 乘子 $M(\mathrm{PSL}(3,4))\cong C_4\times C_{12}$（48 阶），$\mathrm{SL}(3,4)$ 是其一般 3 阶商覆盖；（b）$\mathrm{PSU}(3,2)$（72 阶）可解，而 $\mathrm{PSU}(3,q)$ 对所有 $q\ge 5$ 为单群。Python 第一性原理构造 216 阶显式矩阵群 $\mathrm{SU}(3,2)/\mathbb{F}_4$ 与 72 阶 $\mathrm{PSU}(3,2)$，Burnside–Dixon 分解给出无扭曲维数 `[1,1,1,1,2,8]` vs. 扭曲维数 `[3,3,3,3,6]`，精确复现 $\Delta S_3 = -200, \Delta S_4 = -2496$（残差 $5.45\times 10^{-13}$）。
2. **LSZ 单调双向刻刀收紧（Tier A: `lsz_tightens_lower_and_class_ceiling`, `lsz_tightens_simplex_upper_jaw`）**：
   证明将最小维数下界从上闭链阶 $m$ 提升至任意 $d_0 \ge m$（含经典 Landazuri–Seitz–Zalesskii 下界 $d_{\mathrm{LSZ}}$ 与扇区实际最小维数 $d_{\min}$）单调收紧四次单纯形上颚 $U_4(G,r,d_0)\le U_4(G,r,m)$（$r\ge 2, m<d_0$ 时严格收紧）；严格区分经典 $d_{\mathrm{LSZ}}$ 与扇区 $d_{\min}$（覆盖 $2.\mathrm{PSL}(2,7/11/13)$、例外 $3.\mathrm{PSL}(3,4)$ 与一般 $3.\mathrm{PSL}(3,7)$，上颚缩窄达 `23.4%–49.4%`）。
3. **普遍 Welch 帧势下界与显式射影 $t$-设计（Tier A: `welch_frame_potential_lower_bound` + Tier B 群闭合核验）**：
   证明 $N^2 \le D_t\sum_a \mu_a^2$；第一性原理构造 $\mathrm{SU}(2)$ 中 120 阶二元二十面体群 $2.A_5$（全表 $120\times 120$ 乘法闭合，幺正误差 $3.56\times 10^{-17}$，12 条射线构成 $\mathbb{C}^2$ 中精确 **5-设计**）及 $\mathrm{SU}(3)$ 中 1,080 阶 Valentiner 群 $3.A_6$（全量左右生成元闭合，45 条与 36 条射线均构成 $\mathbb{C}^3$ 中精确 **3-设计**，Welch 缺口 $<10^{-15}$）。

![Stage I Rank-2 Ennola Sign Dichotomy, LSZ Chisel and Welch t-Designs](../figures/fig5_stage1_rank2_ennola_and_designs.png)

### 7.2 阶段 II（Module 7: `lean/DijkgraafWittenAnomaly.lean` — 19 项零公理声明：13 `theorem` + 6 `def`）：$H^3(G,A)$ Dijkgraaf–Witten 斜积反常、$\mathbb{Z}^3/\mathbb{F}_p^3$ 杯积–行列式上同调与非整融合障碍
1. **斜积同态 $\theta_g: H^3(G,A)\to H^2(C_G(g),A)$（Tier A: `slantProductTwoCocycle`, `slantProduct_threeCoboundary_is_twoCoboundary`, `d8NonAbelianCentralizer`）**：
   零依赖构建归一化 3-上闭链、3-上边缘与中心化子群 $C_G(g)$，经精确 4-洗牌五边形恒等式证明 $\theta_g(\omega)(x,y)=\omega(g,x,y)\omega(x,g,y)^{-1}\omega(x,y,g)$ 构成 Module 1 的归一化 2-上闭链并诱导良定义群同态，且电扇区恒平凡（$\theta_1(\omega)\equiv 1$）。
2. **Type-III $\mathbb{Z}_2^3$ 磁扇区反常与任意单射扩张禁戒（Tier A: `typeIII_all_magnetic_sectors_nontrivial`, `typeIII_forbids_1d_over_any_extension`, `typeIII_not_3coboundary_over_any_extension`）**：
   对 $\omega_{\mathrm{III}}(a,b,c)=(-1)^{a_0 b_1 c_2}\in Z^3(\mathbb{Z}_2^3,\mu_2)$，证明全部 7 个非零磁通扇区 $g\neq 0$ 皆具非平凡交换子通量，从而在**任意单射系数扩张 $\mu_2\hookrightarrow B$（含 $\mathbb{C}^\times$）**上彻底禁止 1 维磁任意子。Python 穷举验证全部 4,096 个五边形四元组，确认扭曲量子双 $\mathcal{D}^{\omega_{\mathrm{III}}}(\mathbb{Z}_2^3)$ 将 64 个阿贝尔任意子压缩为 **22 个任意子**（$8\times 1\mathrm{D} + 14\times 2\mathrm{D}$，总维数 $\sum d_a^2=64$ 守恒，$\sum d_a^4: 64\to 232$；参见 de Wild Propitius 1995）。
3. **$\mathbb{Z}^3 / \mathbb{F}_p^3$ 杯积 vs. 行列式 3-上闭链恒等式（Tier A 零公理: `z3CupCocycle`, `z3DetCocycle`, `det_minus_six_cup_is_3coboundary`, `slant_cup_commutator_eq_det`）**：
   在一般整格 $\mathbb{Z}^3$ 上构造杯积 $\omega_{\mathrm{cup}}(x,y,z)=x_1 y_2 z_3$ 与三阶行列式 $\omega_{\det}(x,y,z)=\det(x,y,z)$，显式给出归一化 2-上链 $\beta$ 零公理证毕 $\omega_{\det} - 6\omega_{\mathrm{cup}} = \delta\beta$ 及斜积交换子对偶 $\theta_g(\omega_{\mathrm{cup}})(x,y)-\theta_g(\omega_{\mathrm{cup}})(y,x)=\det(g,x,y)$，从根本上解释 $\omega_{\det}$ 在特征 $p\in\{2,3\}$ 中退化为上边缘、而在一切 $p\ge 5$ 中具精确阶 $p$。
4. **非整融合范畴无理维数障碍（Tier A: `fibonacci_fusion_no_rational_dim`, `ising_fusion_no_rational_dim`）**：
   通过无条件奇偶无穷递降法在 Lean 4 内核证毕 Fibonacci（$d^2\neq d+1$）与 Ising（$d^2\neq 2$）均无有理量子维数，严格刻画整群论模张量范畴 $\mathrm{Rep}(\mathcal{D}^\omega(G))$ 与非整 $U_q(\mathfrak{g})/\mathrm{SU}(2)_k$ 范畴的数学边界。

![Stage II Type-III DW Magnetic Splitting and Fusion Obstruction](../figures/fig6_stage2_dw_typeIII_and_fusion.png)

### 7.3 阶段 III（Module 8: `lean/HighDimCat0AndMagic.lean` — 26 项零公理声明）：普遍雪花 $\mathrm{CAT}(0)$ 盲区、$\mathcal{L}(\mathbb{F}_q^n)$ 模 4 周期不定 Sylvester 惯性、无穷 $M_k$ 障碍与稳定子魔法态三级层级
1. **红蓝对抗原创发现——普遍雪花 Berg–Nikolaev 盲区定理（Tier A 零公理: `snowflake_sqrt_always_obeys_berg_nikolaev`）**：
   在穷举校验 $\mathcal{L}(\mathbb{F}_2^4)$ 全部 $67^4 = 20{,}151{,}121$ 个四元组得到 0 违背（却存在 36 个负 Gram 特征值！）后，我们在 Lean 4 中字面零公理证毕：对**任意对称伪度量空间 $(X,d)$**，其平方根雪花 $(X,\sqrt{d})$ **恒满足 4 点 Berg–Nikolaev $\mathrm{CAT}(0)$ 不等式**（$\Delta \le 2\min(d(x,y),d(z,w))$），彻底揭示 4 点 Berg–Nikolaev 对雪花曲率盲视而 5 点 Schoenberg 负型一击即中的本质几何机理。
2. **无穷族 $M_k$ ($k\ge 3$) 严格 Lorentz 障碍与 $\mathcal{L}(\mathbb{F}_q^n)$ 模 4 周期不定 Sylvester 惯性律（Tier A 零公理: `mk_diamond_schoenberg_exact_formula`, `mk_diamond_no_euclidean_sqrt_embedding`, `subspace_pos_sub_neg_eq`, `subspace_neg_gt_pos_iff_dvd_four`, `cert_f2_subspace_inertia_table`）**：
   对任意 $k\ge 3$ 的钻石格 $M_k\cong\mathcal{L}(\mathbb{F}_p^2)$（$k=p+1$，严格 Lorentz 惯性指数 $(k-1,1,2)$ / 未中心化 $(k+1,1,0)$，单负特征值），证毕精确公式 $Q(M_k)=4k(k-2)>0$ 与 $\lambda_{\min}(M_k)=-\frac{k-2}{k+2}$，无条件排除向一切正尺度 $\mathbb{Z}^n$（全部 $\mathbb{Q}^n$，经 Schoenberg 1938 至全部 $\mathcal{H}$）的等距嵌入，而精确嵌入 $k$ 页 $\mathrm{CAT}(0)$ 开书 $\mathbb{R}\times T_k$。高维子空间格 $\mathcal{L}(\mathbb{F}_q^n)$（$n\ge 3$）具有多负特征值的**不定 Sylvester 惯性指数**（注：严格区分单负特征值 Lorentz 符号与一般不定 Sylvester 惯性！），经三项 $q$-二项式递推证毕模 4 周期反转定理 $n_- > n_+ \iff 4 \mid n$（在 $q=2, n=1\dots 8$ 上精确为 $n_+ - n_- \in \{1, 2, 1, -6, 1, 218, 1, -27558\}$）。
3. **无界精确乘法稳定子 Ingleton 定理、纯稳定子 vs. 凸多胞体 $\mathrm{STAB}$ 分离与固定 CRT Weyl–Pauli 三级魔法层级（Tier A 零公理: `dual_multiplicative_normal_join_ingleton`, `stabilizer_composite_multiplicative_ingleton`, `a7_crt_stabilizer_rank_ge_eight`, `a7_crt_uniform_schmidt8_fidelity_cap`, `cert_a7_strengthened_magic_hierarchy`）**：
   在字面零公理 `[]` 下证毕涵盖**全部素数、合数及异构局部维数**的纯/单子群码稳定子态 Ingleton 不等式（$\mathrm{Ing}\ge 0$），并严格区分 $\mathrm{Stab}_{\mathrm{pure}}$ 与凸混合 $\mathrm{STAB}=\mathrm{conv}(\mathrm{Stab}_{\mathrm{pure}})$（4 体边际 $\rho_{1234}\in\mathrm{STAB}_4$，距离精确为 `0.0`）：
   - **普遍连续性下界（跨任意局部基）**：AFW + Audenaert 连续性结合纯态变分提升给出 $T(|\Psi_{A_7}\rangle,\,\mathrm{Stab}_{\mathrm{pure},5}) \ge 4.61326\times 10^{-4}$ 与 $T(|\Psi_{A_7}\rangle\langle\Psi_{A_7}|,\,\mathrm{STAB}_5) \ge 2.12821\times 10^{-7} > 0$；
   - **固定异构 CRT Weyl–Pauli 模型 $(420,126,315,315,2520)$ 精确代数界（零公理内核已证）**：跨一切局部酉变换与陪集双射，偶数素因子部分 $E$（维数 $4\times 2\times 1\times 1\times 8 = 64$）迫使 Schmidt 秩 $\ge 8$、稳定子秩 $\chi(|\Psi_{A_7}\rangle)\ge 8$、任意稳定子态保真度 $F_{\mathrm{stab}}\le 1/8$（从而 $T^2 \ge 7/8$）；跨一切陪集双射极小可能秩为 $\min_\iota \mathrm{rank}(\rho_E)=10 > 8$（源于 $F_{20}\cap D_8 = C_4$）；在典范字典序 CRT 基下 $\rho_E$ 为精确有理对角矩阵，满秩 `64` 且 $\lambda_{\max}(\rho_E)=73/2520 < 1/8$（同时诚实披露同质 $(\mathbb{C}^{2520})^{\otimes 5}$ 嵌入与 46 量子比特补零编码边界，见第八节）。

![Stage III Sylvester Inertia Inversion, Infinite Mk Law and Stabilizer Magic](../figures/fig7_stage3_lorentz_inversion_and_magic.png)

### 7.4 阶段 IV（Module 9: `lean/TitsBuildingAndBrownQuillen.lean` — 13 项零公理声明）：Heawood 球面 Tits 建筑、仿射 Bruhat–Tits 树与 Brown $\mathcal{S}_p$ / Quillen $\mathcal{A}_p$ / Bouc $\mathcal{B}_p$ 显式同伦坍缩
1. **Heawood 球面 Tits 建筑 $\Delta(\mathrm{SL}(3,2))$（Tier A 零公理: `heawood_tits_building_regular_and_euler`, `heawood_tits_building_exact_girth_six`）**：
   Lean 字面零公理证毕 14 顶点 Fano 点线关联图为 3-正则二分图（$V=14,E=21,\chi=-7$）、无 3/4/5 圈并给出显式无重 6 圈，精准抵达 $\mathrm{CAT}(1)$ 临界周长 $6\cdot(\pi/3)=2\pi$（欧氏锥 $C_0(\Delta)$ 为 $\mathrm{CAT}(0)$），非平凡邻接特征值 $\pm\sqrt{2} < 2\sqrt{2}$。
2. **仿射 Bruhat–Tits 树无雪花 $\mathrm{CAT}(0)$（Tier A 零公理: `tree_h_config_obeys_berg_nikolaev_cat0`）**：
   字面零公理证毕任意树度量 H-构型全部三种配对均严格满足原始平方版 Berg–Nikolaev $\mathrm{CAT}(0)$ 不等式（涵盖仿射 Bruhat–Tits 树 $T_{p+1}$）。
3. **严格区分 Brown $\mathcal{S}_p(G)$、Quillen $\mathcal{A}_p(G)$ 与 Bouc $\mathcal{B}_p(G)$ 及 189 步 Whitehead 单纯坍缩（Tier A 零公理: `a5_all_60_even_perms_and_2subgroups_exhaustive`, `s2_gl3_valid_distinct_and_exhaustive_cert`, `s2_189_step_whitehead_collapse_to_subdiv_heawood`, `quillen_a2_isomorphic_to_subdiv_heawood` + Tier B 精确 $\mathbb{Z}$-Smith 标准形）**：
   明确区分 **Brown (1975)** 非平凡 $p$-子群偏序集 $\mathcal{S}_p(G)$、**Quillen (1978)** 非平凡初等阿贝尔 $p$-子群偏序集 $\mathcal{A}_p(G)$ 与 **Bouc (1984)** $p$-根基子群偏序集 $\mathcal{B}_p(G)$：
   - 在 $A_5$ 上，Lean 内核穷举全部 60 个偶置换，证实 $\mathcal{S}_2(A_5) = \mathcal{A}_2(A_5)$（恰有 20 个非平凡 2-子群：$15 C_2 + 5 V_4$，$f=(20,15,0), \chi=5\equiv 1\pmod 4$）；
   - 在 168 阶 $\mathrm{GL}(3,\mathbb{F}_2)\cong\mathrm{PSL}(2,7)$ 上，Lean 内核穷举全部 64 个 2-幂阶矩阵，证毕 $\mathcal{S}_2$ 恰含 77 个非平凡 2-子群（$21 C_2 + 21 C_4 + 14 V_4 + 21 D_8$，$f=(77,231,147)$），并在字面零公理下逐步执行 **189 步显式 Whitehead 初等单纯坍缩**（$21+84+42$ 边-面坍缩 $+ 42$ 叶-边坍缩，每步保持欧拉示性数 `collapsesTo_preserves_euler`），将 $\Delta(\mathcal{S}_2)$ 收缩至 1 维 Bouc 根基核 $\Delta(\mathcal{B}_2)$（$f=(35,42,0), \chi=-7$），同时证毕 $\Delta(\mathcal{B}_2)\cong\Delta(\mathcal{A}_2)\cong\mathrm{Subdiv}(\mathrm{Heawood})$！Python 纯整数 Smith 标准形直接计算 $\partial_1\in\mathbb{Z}^{77\times 231}$（76 个不变因子全为 `1`）与 $\partial_2\in\mathbb{Z}^{231\times 147}$（147 个不变因子全为 `1`），严格证明整系数同调无挠：$H_*(\Delta(\mathcal{S}_2);\mathbb{Z})\cong (\mathbb{Z},\mathbb{Z}^8,0)$。

![Stage IV Heawood Tits Building, Ramanujan Gap and Brown-Quillen Homology](../figures/fig8_stage4_tits_building_and_brown_quillen.png)

---

## 八、外部数学审计修复总账、Module 10 新增定理、诚实边界披露与完整学术参考文献

### 8.1 外部 GPT-6.3 审计勘误修复与多头对抗深化总表

我们衷心致谢外部 GPT-6.3 数学审计报告（18 页详细审阅与扩展建议）精准指出的文稿勘误与深化方向，并在本项目 10 代理红蓝对抗树下进一步发现了若干微妙反例与精确边界，全部落实于代码、测试与零公理 Lean 4.36.0 内核（新增 [`lean/ZeroAxiomCore.lean`](../lean/ZeroAxiomCore.lean)、[`lean/SpectralSieveAndSingleCrossing.lean`](../lean/SpectralSieveAndSingleCrossing.lean) 与 [`python/verify_cotg_v4_extensions.py`](../python/verify_cotg_v4_extensions.py)）：

| 审计议题 | 历史版本问题 / 审计建议 | 对抗树深化发现与最终零公理修复结果 |
| :--- | :--- | :--- |
| **1. 秩 2 Ennola 多项式** | 文稿 §3.1/§7.1 误印为 10 次多项式（$4q^7\dots -13$），而 Lean `HigherRankAndDesigns.lean` 与 `verify_cotg_v3_stages.py` 为正确 11 次式 | 统一对齐至 $P_{A_2}(q)=8q(q+1)^2(q^2+q+1)^2(4q^4-6q^3+7q^2-6q+4)$（Lean `ennolaRank2Poly_factored_eq_expanded_and_scaled`），并在单元测试中加入永久回归护栏。 |
| **2. 零浮点整数类代数与循环中心 Möbius 反演** | Burnside–Dixon 使用浮点特征分解；建议引入整数柄算子 $K$、中心算子 $Z_U$ 与循环中心 Möbius 反演 | 在 `verify_cotg_v4_extensions.py` 中对 $\mathrm{SU}(3,2)$（216）、$6.A_6$（2,160，精确反演 $S_4(6)=44064$）与 **60,480 阶 $\mathrm{SL}(3,4)$**（$28\times 28$ 整数类矩阵 Faddeev–LeVerrier + Cayley–Hamilton 零矩阵断言）实现零浮点恢复；并在 Lean `cert_6A6_cyclic_center_mobius_inversion` 形式化；同时以 $Q_8\times C_2$ ($Z\cong V_4$) 证实非循环中心不能仅按阶合并。 |
| **3. Stem 扩张前提、离散整除谱筛与全阶单次穿越二分** | 相等 $\mathrm{ord}(\chi)=m$ 隐含要求 stem 扩张 $Z\le [H,H]$；引入整除谱筛 $m\mid d_i\mid |G|$ 与离散尾核单次穿越 | 在 Module 10 零公理证明非 stem 反例 $1\to C_4\to C_4\circ D_8\to V_4\to 1$（`cert_non_stem_c4_d8_counterexample`，$4\nmid 2$）、离散谱筛唯一性与诚实歧义极限（`cert_discrete_spectral_sieve_uniqueness_and_honest_limits`：$2.A_5, 2.\mathrm{PSL}(2,7), 6.A_6, 2.\mathrm{PSL}(2,11/13)$ 唯一；$2.A_6$ 留 2 候选、$3.A_6$ 留 3 候选、$2.\mathrm{PSL}(2,17)$ 留 5 候选），并证明**对一切整数阶 $k\ge 3$ 的纯 `Int` 离散 Abel 单次穿越谱矩二分定理**（`single_crossing_moment_pos_all_k_ge_3`）；同时修正 $\mathrm{PSU}(3,q)$ 低阶核 $E(t)$ 在 $[b+1,a]$ 上的零平台枢轴，导出唯一 Rényi 交叉点 $\beta_*(q)\nearrow 1/6$。 |
| **4. 格基数、10 元 $\mathrm{Norm}(\mathrm{SL}(2,5)^2)$ 与模 4 惯性** | 误写 $B_2=\mathrm{Norm}(C_2\times C_2)$（实为 5 元 $M_3$）；高维 $\mathcal{L}(\mathbb{F}_q^n)$ 多负特征值宜称不定 Sylvester 惯性 | 修正 $B_2=\mathrm{Norm}(C_2\times C_3)=\mathrm{Norm}(A_5^2)$；穷举完整 **10 元 $\mathrm{Norm}(\mathrm{SL}(2,5)^2)$**（惯性 $(5,1,4)$，精确等距嵌入 $\mathbb{R}^2\times(\mathbb{R}\times T_3)$）对比其 5 元中心子格 $M_3\hookrightarrow\mathbb{R}\times T_3$；在 Module 8 零公理证毕 $\mathcal{L}(\mathbb{F}_q^n)$ 模 4 惯性反转定理 $n_->n_+\iff 4\mid n$。 |
| **5. 数域精确 $t$-设计与 $H^3(\mathbb{F}_p^3)$ 杯积/行列式** | 浮点 Welch 核验升级为精确代数数域；阐明 $H^3(\mathbb{F}_p^3)$ 杯积 vs 行列式 3-上闭链 | 在 $\mathbb{Q}(\sqrt{5},\zeta_3)$ 零浮点核验 $2.A_5$ (12/20 射线 5-设计) 与 $3.A_6$ (45/36 射线 3-设计)，并在 Lean Module 6 零公理证毕 $\mathbb{Z}[\sqrt{5}]$ 精确 Welch 矩与 $C_{10}$ 特征值 Galois 障碍；在 Module 7 零公理证毕 $\mathbb{Z}^3$ 上 $\omega_{\det}-6\omega_{\mathrm{cup}}=\delta\beta$（解释 $p=2,3$ 时 $\omega_{\det}$ 平凡而 $p\ge 5$ 非平凡）及斜积交换子等于三阶行列式。 |
| **6. 字面零公理 Lean 4.36.0 与定理/定义透明拆分** | 原 115 项声明中 101 项依赖 Lean 标准公理 `{propext, Quot.sound, Classical.choice}`，且未分开列出 `theorem` 与 `def` 数量 | 构建纯 Martin-Löf 微内核 `ZeroAxiomCore.lean`（含多元 `MPolyZ` / 一元 `PolyZ` 反射归一化器与 `Mat2Z` 显式 Pauli 射影表示推导 `pauliDerivedDetWitness`）：**`AuditAll.lean` 全部 161/161 项声明（142 `theorem` + 19 `def`）及全库 688/688 项公开 `theorem`/`def`/`abbrev` 声明 100% 字面零公理 `[]`**！ |

### 8.2 诚实适用边界、反例披露与开放问题（Scope Boundaries & Open Problems）

为确保开源成果的最高学术诚信，我们明确列出本框架各结论的精确适用前提与开放边界：
1. **域特征与 Stem 中心扩张前提**：
   - Plancherel 守恒 $\sum d_i^2 = |G|$ 与射影不可约维数整除群阶 $d_i \mid |G|$ **严格要求分裂域特征不整除群阶**（$\mathrm{char}(F)\nmid |G|$，如 $\mathbb{C}$）。在正特征 $p \mid |G|$ 下两者均失效：例如 $2.\mathrm{PSL}(2,11)=\mathrm{SL}(2,11)$ 在 $\overline{\mathbb{F}_{11}}$ 上的扭曲不可约模维数为 `[2, 4, 6, 8, 10]`，其中 $8 \nmid 660$ 且 $\sum d_i^2 = 220 \neq 660$（但局部上同调整除律 $m \mid d_i$ 仍保留）。
   - 将中心特征标阶 $\mathrm{ord}(\chi)$ 直接等同于上同调阶 $m=\mathrm{ord}([\alpha_\chi])$ **严格要求 stem 中心扩张 $Z \le [H, H]$**（参见 Module 10 零公理反例 $C_4 \circ D_8$）。
2. **离散整除谱筛的有限分辨率极限与非循环 Schur 乘子**：
   - 算术谱筛 $(m \mid d_i \mid |G|,\, d_i \ge d_0,\, \sum d_i^2 = |G|)$ 能唯一锁定 $2.A_5, 2.\mathrm{PSL}(2,7), 6.A_6(m=6), 2.\mathrm{PSL}(2,11), 2.\mathrm{PSL}(2,13)$ 的扭曲维数多重集，但**并非普遍唯一判据**：在 $2.A_6$ 上保留 2 个候选（`[4,4,8,8,10,10]` 与 `[4,6,6,8,8,12]`），在 $3.A_6$ 上保留 3 个候选，在 $3.\mathrm{PSL}(3,4)$ 上保留 285 个候选，且对 $2.\mathrm{PSL}(2,q)$ 自 $q \ge 17$ 起失去唯一性；此外非循环乘子（如 $M(\mathrm{PSL}(3,4))\cong C_3\times C_4\times C_4$）中相同上闭链阶 $m=4$ 的不同上同调类（$4_1.\mathrm{PSL}(3,4)$ vs. $4_2.\mathrm{PSL}(3,4)$）具有不等价的维数谱。
3. **量子魔法态下界的希尔伯特空间编码模型依赖性**：
   - $|\Psi_{A_7}\rangle$ 的强代数下界（$\chi \ge 8$, $F_{\mathrm{stab}}\le 1/8$, 典范 CRT $\lambda_{\max}(\rho_E)=73/2520$, 极值陪集双射 $\min_\iota\mathrm{rank}(\rho_E)=10$）严格针对**固定异构局部维数 $(420,126,315,315,2520)$ 上的 CRT Weyl–Pauli 稳定子集**。若改为同质 $(\mathbb{C}^{2520})^{\otimes 5}$ 群嵌入，则该态本身即是非阿贝尔群码子群态；若通过计算基朴素补零嵌入 46 量子比特 $(\mathbb{C}^2)^{\otimes 46}$（$9+7+9+9+12=46$），由于计算基量子比特稳定子态支集基数恒为 $2^k$，计算基稳定子态保真度上界恰为 $F_{\mathrm{comp,46q}} \le 2048/2520 = 256/315$（极小保真度缺口 $1 - F \ge 59/315$）。
4. **后续开放问题（Open Problems）**：
   - 任意秩 $A_n / {}^2A_n$（$n \ge 3$）Deligne–Lusztig 扭曲四次谱矩差 $\Delta S_4$ 的闭合 Ennola 多项式正性证明；
   - 非循环中心（如 $M(\mathrm{PSL}(3,4))$ 或 $C_2\times C_2$）在子群格 Möbius 反演下的纯整数类代数特征标度分离算法；
   - 在零外部依赖 Lean 4 中进一步形式化代数闭分裂域上的完整 Maschke–Wedderburn 定理（将当前 Tier A–C 桥接推进至 Tier A）。

### 8.3 学术参考文献 (References)

1. I. Schur, *Über die Darstellung der endlichen Gruppen durch gebrochene lineare Substitutionen*, J. Reine Angew. Math. **127** (1904), 20–50; **132** (1907), 85–137.
2. I. J. Schoenberg, *Metric spaces and positive definite functions*, Trans. Amer. Math. Soc. **44** (1938), 522–536.
3. G. Birkhoff, *Lattice Theory*, Amer. Math. Soc. Colloq. Publ., Vol. 25, 1940 (3rd ed., 1967).
4. V. Ennola, *On the characters of the finite unitary groups*, Ann. Acad. Sci. Fenn. Ser. A I **323** (1963), 1–35.
5. G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*, Z. Wahrscheinlichkeitstheorie Verw. Gebiete **2** (1964), 340–368.
6. A. W. Ingleton, *Representation of matroids*, in *Combinatorial Mathematics and its Applications* (D. J. A. Welsh, ed.), Academic Press, 1971, pp. 149–167.
7. W. A. Simpson and J. S. Frame, *The character tables for $\mathrm{SL}(3,q)$, $\mathrm{SU}(3,q^2)$, $\mathrm{PSL}(3,q)$, $\mathrm{PSU}(3,q^2)$*, Canad. J. Math. **25** (1973), 486–494.
8. L. R. Welch, *Lower bounds on the maximum cross correlation of signals*, IEEE Trans. Inform. Theory **20** (1974), 397–399.
9. V. Landazuri and G. M. Seitz, *On the minimal degrees of projective representations of the finite Chevalley groups*, J. Algebra **32** (1974), 418–443.
10. K. S. Brown, *Euler characteristics of groups: The $p$-fractional part*, Invent. Math. **29** (1975), 1–5.
11. D. Quillen, *Homotopy properties of the poset of nontrivial $p$-subgroups of a group*, Adv. Math. **28** (1978), 101–128.
12. R. B. Howlett and I. M. Isaacs, *On groups of central type*, Math. Z. **179** (1982), 555–569.
13. S. Bouc, *Homologie de certains ensembles ordonnés*, C. R. Acad. Sci. Paris Sér. I Math. **299** (1984), 49–52.
14. R. Dijkgraaf and E. Witten, *Topological gauge theories and group cohomology*, Comm. Math. Phys. **129** (1990), 393–429.
15. M. de Wild Propitius, *Topological interactions in broken gauge theories*, Ph.D. Thesis, Univ. Amsterdam (1995), `arXiv:hep-th/9511195`.
16. M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren Math. Wiss., Vol. 319, Springer, 1999.
17. K. M. R. Audenaert, *A sharp continuity estimate for the von Neumann entropy*, J. Phys. A **40** (2007), 8127–8136.
18. I. D. Berg and I. G. Nikolaev, *Quasilinearization and curvature of Aleksandrov spaces*, Geom. Dedicata **133** (2008), 195–218.
19. W. Mao and B. Hassibi, *Violating the Ingleton inequality with finite groups*, Proc. 47th Annual Allerton Conference (IEEE), 2009, pp. 1358–1365.
20. B. Kunyavskii, *The Bogomolov multiplier of finite simple groups*, in *Cohomological and Geometric Approaches to Rationality Problems*, Progr. Math., Vol. 282, Birkhäuser, 2010, pp. 209–217.
21. S. Y. Looi and R. B. Griffiths, *Tripartite entanglement in qudit stabilizer states and application in quantum error correction*, Phys. Rev. A **84** (2011), 052306.
22. D. Bryant and P. F. Tupper, *Hyperconvexity and tight-span theory for diversities*, Adv. Math. **231** (2012), 3172–3198.
23. N. Linden, F. Matúš, M. B. Ruskai, and A. Winter, *The quantum entropy cone of stabiliser states*, LIPIcs TQC **22** (2013), 270–284.
24. A. Winter, *Tight uniform continuity bounds for quantum entropies: conditional entropy, relative entropy distance and energy constraints*, Comm. Math. Phys. **347** (2016), 291–313.
25. M. Mattila and P. Haukkanen, *Studying the various properties of MIN and MAX matrices — elementary vs. more advanced methods*, Special Matrices **6** (2018), 101–112 (`arXiv:1804.03047`).

> **完整出版级专著与可复现资产**：完整英文学术 LaTeX 手稿见 [`paper/cotg_v3_monograph.tex`](../paper/cotg_v3_monograph.tex)，逐页视觉检视 PDF 见 [`paper/cotg_v3_monograph.pdf`](../paper/cotg_v3_monograph.pdf)，四阶段多代理红蓝对抗与字面零公理审计全记录见 [`results/adversarial_audit_summary.md`](../results/adversarial_audit_summary.md)。
