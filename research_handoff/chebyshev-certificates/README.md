# Chebyshev 零点和的批量核验

这份交接从 Mertens 低段实验中提取了可复用的 Lean 引理和数值程序。面向有限区间的 Chebyshev 单侧界，主要开销是零点区间的定号与整个区间上带符号零点和的取界。这里使用带状 Dirichlet 和、定点打包卷积以及带余项的网格插值。 [Büthe 的显式界](https://arxiv.org/html/1511.02032v2#S6) · [已有的 `0.94` 证书实测](https://github.com/COH2357/goldbach-094-cert)

## 与 Büthe 路线的差异

Büthe 对 $x$ 两侧的邻域做 Logan 核平滑，使用 FFT 和带限插值求双侧紧界。这里的平滑把 $\psi(xrs)$ 在 $0<r,s\le1$ 上作两次紧支撑平均，单调性直接给出 $\psi(x)$ 的单侧下界。在 RH 下，通过显式公式把较低零点的相位和与高位尾项分开。这个设计允许从下游实际需要的误差倒推截断高度。批量实现再把定点卷积和控制值比较化成大整数乘法与掩码，便于 Lean 内核按块核验。 [Büthe 第 3–4 节](https://arxiv.org/html/1511.02032v2#S3) · [紧支撑窗口引理](lean/CompactWindow.lean)

## 怎样接到 `0.94` 的题目

1. 先确定父题实际需要哪一侧。证明 $x-\psi(x)$ 的上界时，可用被阶跃权逐点控制的平滑权给 $\psi(x)$ 做下界。对另一侧选相应的上包络。分别核对平滑主项、阶跃端点和显式公式的余项。
2. 取高度 $T$，把较高零点的贡献用零点计数和核衰减控制。对选出的较低零点用符号变化认证区间，并检查区间互不相交。未列零点和额外重数也要计入预算。适用的已验收显式公式与 RH 入口见仓库指南。 [显式界入口](../../docs/GRH_EXPLICIT_BOUNDS.md)
3. 在 $t=\log x$ 网格上计算带符号的零点和。固定 Riemann–Siegel 截断长度时，可以用一次打包卷积产生一整段有限 Dirichlet 和，再插值到各个括区端点。先单独验证对数、相位、修正项和截断误差，合到端点 Hardy $Z$ 的符号检查里。低位或难以定号的行可以单独回退到 Euler–Maclaurin。 [Riemann–Siegel 与 Euler–Maclaurin 源码](https://github.com/smmercuri/zeta)
4. 对于已核验的零点区间，每个半宽可独立选取。`sum_phase_error` 把系数扰动和相位扰动按项相加，因而可以给难定号、谱权又小的零点留较宽的区间。需要在原题的整个 $\log x$ 窗口重核总误差。
5. 在相位网格的每个单元上检查四个样点构造的 Bernstein 控制值。`upper_on_cell` 把控制值上界、样点误差和四阶导数界合成整个单元的上界。完成各带后，可把同一批已核验零点复用于相邻题目。素数倒数和的收口见本仓的显式界模块。 [Mertens Abel 与端点工具](../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)

针对 $0.94$，还需为目标区间核定平滑与尾项参数，完成全量零点区间和网格输入的认证，并让该侧的总误差界落到 $0.94\sqrt{x}$ 以内。Mertens 的较宽单侧预算可以用来练通这条链，紧界或长区间需要独立的误差预算。 [Büthe 论文](https://arxiv.org/html/1511.02032v2) · [同行 Mertens 路线](../../docs/MERTENS_PEER_LEARNING.md)

## Lean 核验

使用带有已构建 Mathlib 的 Lean `v4.36.0` 环境。以下命令从 Mathlib 或采用同一版本的 Lake 工程执行，`bundle` 指向本目录的绝对路径，`work` 指向仓库外的临时目录。

```sh
lake env node "$bundle/check-lean.mjs" "$work/lean"
lake env node "$bundle/check-lean.mjs" "$work/lean" --chirp-65536
```

第二条附带一次 $65\,536$ 点的旋转因子内核检查。它从索引直接生成两份打包值，检查所有字段的范围，将 64 个分散的角度与标量定点参考值比较。数学逼近误差的引理在 `ChirpHornerMath.lean`。

| Lean 文件 | 可直接调用的结果 |
| --- | --- |
| [`CompactWindow.lean`](lean/CompactWindow.lean) | 正的紧支撑积分权对应的归一化复窗口模长至多为 1 |
| [`PhaseAlgebra.lean`](lean/PhaseAlgebra.lean) | 复指数平移、逐项误差预算 `sum_phase_error`、Taylor 余项与卷积扰动 |
| [`BandInterpolation.lean`](lean/BandInterpolation.lean) · [`BandedDirichlet.lean`](lean/BandedDirichlet.lean) | Lagrange 余项、32 点频率分配、18 点时间插值及截短 Bluestein 恒等式 |
| [`PackedConvolution.lean`](lean/PackedConvolution.lean) · [`PhaseFixed.lean`](lean/PhaseFixed.lean) | 整数乘积的有符号卷积系数、并行字段比较、逐字段乘法与定点舍入误差 |
| [`GridInterpolation.lean`](lean/GridInterpolation.lean) | `upper_on_cell` 用四个近似样点和四阶导数界覆盖连续单元 |
| [`PackedChirp.lean`](lean/PackedChirp.lean) · [`CheckChirp65536.lean`](lean/CheckChirp65536.lean) | 由整数运算生成旋转因子，以及 `decide +kernel` 样例 |

例如 `upper_on_cell` 在归一化单元 $[0,1]$ 上给出上界 $M+4\varepsilon/3+3K/128$。其中 $M$ 同时界住两个内侧样点和两个 Bernstein 控制值，$\varepsilon$ 是每个样点的认证误差，$K$ 是在 $[-1,2]$ 上对四阶导数绝对值的上界。若实际步长为 $h$，应对 $f(t_0+h\,u)$ 应用该定理，导数预算带因子 $h^4$。 [连续单元的定理](lean/GridInterpolation.lean)

## 跑真实零点样本

需要 Node.js、支持 `__int128` 的 C++20 编译器及 GNU MP。下面下载 Andrew Odlyzko 的 `zeros6` 表。原始文本约 36 MB，实测使用的 SHA-256 为 `2ef7b752c2f17405222e670a61098250c8e4e09047f823f41e2b41a7b378e7c6`。表中的小数是候选中心。 [原始数据](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/)

```sh
bundle=/path/to/toolkit/research_handoff/chebyshev-certificates
work=$(mktemp -d)
curl -fL https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros6 -o "$work/zeros6.txt"
sha256sum "$work/zeros6.txt"
g++ -std=c++20 -O3 "$bundle/native/dirichlet-band.cpp" -lgmp -o "$work/dirichlet-band"

"$work/dirichlet-band" "$work/zeros6.txt" 398 0.00009
node "$bundle/zero-spectrum.mjs" "$work/zeros6.txt" "$work/spectrum.terms"
"$work/dirichlet-band" --spectrum "$work/spectrum.terms" 8192 "$work/spectrum.csv"
```

Windows 下若 MinGW 没有 GMP 头文件，可以使用 Windows Lean `v4.36.0` 附带的 `libgmp.a`。`$bundle` 与 `$work` 同上，`$leanRoot` 是 `lean --print-prefix` 返回的工具链目录。

```powershell
g++ -std=c++20 -O3 -DCERT_USE_LEAN_GMP_ABI "$bundle/native/dirichlet-band.cpp" `
  "$leanRoot/lib/libgmp.a" -o "$work/dirichlet-band.exe"
& "$work/dirichlet-band.exe" "$work/zeros6.txt" 398 0.00009
node "$bundle/zero-spectrum.mjs" "$work/zeros6.txt" "$work/spectrum.terms"
& "$work/dirichlet-band.exe" --spectrum "$work/spectrum.terms" 8192 "$work/spectrum.csv"
```

- 固定截断 `398` 的实数网格约有 80,144 个节点。程序在 9,544 个候选零点的 19,088 个区间端点上，把插值后的主和与直接求和对照。Windows 实测最大差约 $1.1\times10^{-10}$。
- `--spectrum` 接受以空白分隔的三列 `ω re im`，其中 $0\le\omega<2\pi$ 表示每一步的弧度。输出 $\sum_j (\mathrm{re}_j+i\,\mathrm{im}_j)\exp(-i\omega_j u)$ 的等距网格，整数偏移量 $u$ 以网格中点为零。示例使用 2,048 个真实候选纵坐标及系数 $(1/2+i\gamma)^{-1}$，在 8,192 个节点上计算，抽查 128 点的最大差约 $4.8\times10^{-12}$。
- C++ 的卷积是整数 GMP 运算。频率坐标、权重初值和标量对照使用浮点数。用于定理时，需要给生成的系数及旋转因子补上可由 Lean 核验的误差界，再用 `PackedConvolution.lean` 与 `GridInterpolation.lean` 从字段检查推出谱和的不等式。

## 复跑预算

原始开发实验里，约 400 万个候选端点的批量主和用时 29 秒，约 322 万个节点的定点相位扫描用时 74 秒。这两个是数值阶段的计时。另一个端到端的逐条 Lean 样本中，128 个高段括区的编译用时 64 秒、本地重放用时 70 秒，编译产物约 103 MiB。独立的打包旋转因子内核样本曾在 5.4 秒内生成 65,536 个角度，峰值约 3.2 GiB。

后续可先对一批真实数据量出完整核验时间，并在扩大批次前记录候选数据和编译产物的大小。单侧显式界需要同一次核验覆盖真实零点区间、网格包络与尾项预算。发布的数值输出可作为生成证书的输入，Lean 证明的输入条件应逐一由同一份证书兑现。
