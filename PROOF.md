# 1103 公式的 Lean 证明路线

以下按数学依赖分段。各节说明中间引理的前提，最后一节说明如何在 Lean 内解除这些前提。

## 证明进度

- [Series](RamanujanPi/Series.lean) 用升阶乘归纳证明系数恒等式，得到每项的统一比值上界 25/99⁴，由此证明可求和。
- [Parameters](RamanujanPi/Parameters.lean) 在 4α(1−α)=99⁻⁴ 且 α≤1/2 的前提下，证明 √58(1−2α)=2√2·26390/9801。Weber 特殊点和局部周期变换提供这些前提及乘子。
- [目标与级数拆分](RamanujanPi/Target.lean) 用 HasSum 定义目标，证明与常见写法等价。moments 将求值拆成 F(z)=Σ cₙzⁿ 与 M(z)=Σ n cₙzⁿ，两者分别证明了收敛性。这里 z=99⁻⁴，cₙ=(1/4)ₙ(1/2)ₙ(3/4)ₙ/(n!)³。

- [逐项求导](RamanujanPi/Derivative.lean) 证明 |x|<1 时的导数公式及 Euler 加权和，analytic_target 将原式化为 F 与 F′ 的求值。
- [模参数换元](RamanujanPi/Pullback.lean) 令 α=(1−√(1−z))/2，U(t)=F(4t(1−t))。已证明 0<α<1/2 和 modular_target 等价式，消去 26390。
- [Clausen 独立检查](RamanujanPi/Proof/Bridge.lean) 证明 G(x)=₂F₁(1/8,3/8;1;x) 满足 G(x)²=F(x) 及导数关系。运行 `sh check-bridge.sh` 验证。当前分支通过 [卷积望远镜](RamanujanPi/Clausen.lean) 和 [幂级数微分](RamanujanPi/Gauss.lean) 自行证明所需特例。

## 二次变换与归一化

[决策日志](DECISIONS.md) 按本机时间追加，记录策略、改动、失败、回退和验证。当前分支用 Lake 统一构建。早期 v1.0.0 的审计结果见 [审计存档](Checks/audit.txt)。

- [Uniqueness](RamanujanPi/Uniqueness.lean) 用两次中值估计证明奇点处归一化解的唯一性。
- [Quadratic](RamanujanPi/Proof/Quadratic.lean) 在 0≤t<1/2 上证明 G(4t(1−t))=Y(t)，其中 Y(t)=₂F₁(1/4,3/4;1;t)。接入 Clausen 后得到 U(t)=Y(t)²。
- [Asymptotic](RamanujanPi/Asymptotic.lean) 记 Y 的第 n 项系数为 aₙ。由 Wallis 乘积证明 n aₙ → 1/(√2π)。
- [Endpoint](RamanujanPi/Endpoint.lean) 对前向差分运用 Abel 极限定理，得到 (1−t)Y(t) → 0 和 t(1−t)Y′(t) → 1/(√2π)，取 t→1⁻。
- [Wronskian](RamanujanPi/Proof/Wronskian.lean) 对任意 0<t<1 证明 √2 t(1−t)[Y′(t)Y(1−t)+Y(t)Y′(1−t)]=1/π。of_modular_values 只剩两个特殊值前提。记 β=1−α，分别为 Y(β)=√29 Y(α) 和 αβ[Y′(β)−√29 Y′(α)]=(2206/9801)Y(α)。

## Weber 分支与 1103

[Guillera 的论文第 6–7 页](https://arxiv.org/pdf/1911.03968v13#page=6) 给出显式特殊点。按文中 Z₂(x)=−256x/(x−64)² 和第 6 节 u₀ 取值，令 s=(√29−5)/2，则 u₀¹²=−64s¹²。[Weber](RamanujanPi/Weber.lean) 已证明 α=s¹²/(1+s¹²) 及 Z₂(−64s¹²)=4α(1−α)=99⁻⁴。该归一化与文中式 (10) 左端相差因子 4。

[MIT 的系数表](https://math.mit.edu/~drew/webermodpoly/phi1_29.new) 保存于 Checks/phi1_29.new。[整数复算脚本](Checks/weber29.py) 检查 SHA-256，令 xy=−(1+i)r、x²+y²=(1−i)rd，用 Newton 和消去 x、y，再以 e=r²+r⁻² 表示倒数对称项。脚本比对 Φ₂₉/(128(1+i)r¹⁵) 压缩所得 28 项与 Lean 源码。这一步由 Python 核对，尚未在 Lean 中证明等价性。

[Curve](RamanujanPi/Curve.lean) 以显式多项式 P 为起点，证明 P(5,2)=0。两个差分因子在该点为 35228505312 和 −11893799008。对任意满足 P(f(e),e)=0 且 f(2)=5 的局部可微分支，Lean 证明 f′(2)=1103/3267，因此 8f′(2)/12=2206/9801。

## 分支、周期匹配与模方程

[Branch](RamanujanPi/Branch.lean) 通过隐函数定理构造局部解析分支 f，在 (e,d)=(2,5) 附近证明 P(d,e)=0 当且仅当 d=f(e)，并证明 f′(2)=1103/3267。[Coordinates](RamanujanPi/Coordinates.lean) 和 [Velocity](RamanujanPi/Velocity.lean) 采用以下坐标。

- r=exp(h)，E=r²+r⁻²，D=f(E)，C=√(D²+4)，V=D′。
- S=r(C−D)/2，L(s)=s¹²/(1+s¹²)，X(h)=L(S(h))，B(h)=1−X(−h)。
- 乘子 M=√(29(C+V)/(C−V))。已证明 X(0)=α、B(0)=1−α、X′(0)=B′(0)=12α(1−α)。[Reduction](RamanujanPi/Proof/Reduction.lean) 证明 M(0)=√29、M′(0)=8824/3267，并将目标归结为局部周期变换。

[Ratio](RamanujanPi/Proof/Ratio.lean) 用 Wronskian 求 R(x)=Y(1−x)/Y(x) 的导数，证明局部关系 R(X)=29R(B) 足以推出原公式。定义 T(s)=R(L(s))。相应的充分条件写在 [Modular](RamanujanPi/Proof/Modular.lean) 的 ModularEquation 中。

> 对任意正实数 u,v，若 T(u)T(v)=29，则 P(1/√(uv)−√(uv), u/v+v/u)=0。

以下选根论证已经完成，不需要把预期的特殊值或局部唯一性额外加入这个命题。

1. [Bounds](RamanujanPi/Bounds.lean) 利用 3/(16n) ≤ aₙ ≤ 1/(3n+1)（n≥1）给出 Y 的对数界。[Matching](RamanujanPi/Proof/Matching.lean) 在 s=exp(−4) 和 s=1/2 证明 T(s) 分列 √29 两侧。对所有充分小的 h，介值定理给出区间中的 s 满足 T(exp(h)s)T(exp(−h)s)=29。
2. [Root](RamanujanPi/Root.lean) 精确分解 P(d,2)。除 d=5 外，d³+3d−2 也贡献正根。匹配区间保证 d=1/s−s≥1，故只能取 5。
3. [Selection](RamanujanPi/Selection.lean) 利用紧性和局部唯一性证明，对充分小的 h，区间内所有满足 P(d,E(h))=0 的匹配点都必须满足 d=D(h)。这一步不要求事先知道 s 随 h 可微。
4. [of_modular_equation](RamanujanPi/Proof/Modular.lean) 将这几步串接为 ModularEquation → Formula。

## 无穷乘积路线

[Nome](RamanujanPi/Proof/Nome.lean) 定义 N(s)=exp(−√2π T(s))，A(q)=∏ₙ₌₁^∞(1+qⁿ)，Uq(q)=√2 q^(1/12) A(q)²。Lean 使用对数级数定义乘积并证明 0<q<1 时对数和收敛。已证明 T(1/s)=1/T(s) 及 T(u)T(v)=29 时 N(u)=N(1/v)²⁹。

of_products 有两个前提。第一个已由 inversion 证明，第二个可由对称性缩小所需区间。

- Inversion 要求对所有 s>0 有 Uq(N(s))=s。
- ProductIdentity 要求对 0<q<1，将 u=Uq(q²⁹)、v=1/Uq(q) 代入上面 P 的关系后恒等于零。

[整数诊断](Checks/nome_series.py) 用 Python 任意精度整数检查 x=L(Uq(q)) 下 Y(x)²=q x′/(x(1−x)) 的前 161 项，以及 t=q^(1/6) 下 128 t¹⁰⁵ P 的前 961 项。前一个是反演路线中的微分恒等式，积分常数已由自对偶点确定。有限项没有证明任何一个无穷恒等式。若后续用模形式消项界，需要另行证明权、群、所有尖点处的性质和所需消项数。

[数值记录](Checks/diagnostics.txt) 由 [branch_points.py](Checks/branch_points.py) 和 [nome_points.py](Checks/nome_points.py) 生成。后者检查 N(Uq(q))，方向与 Inversion 相反。两项诊断均不参与 Lean 证明。

## 从模形式到 1103 公式

中间条件定理为 [of_poly_half](RamanujanPi/Proof/HalfRange.lean)。令 D=q d/dq，x=odds(Uq(q))，A=E₂(q)，L=2A(q²)−A(q)。本节 L 表示 Lambert 级数。Δ 和 Δ₂ 分别取自 q、q² 对应的上半平面虚轴点。已取 C=E₄，Lean 接口允许任意满足下列条件的实函数 C。写 C₂=C(q²)。

| 中间条件 | 精确内容 | 区间 |
|---|---|---|
| [RamanujanD](RamanujanPi/Proof/WeightFour.lean) | A 的导数存在且 12 DA=A²−C | 0<q<1 |
| [PolyLevel](RamanujanPi/Proof/Polynomial29.lean) 第一式 | C+4C₂=5L² | 0<q<1 |
| PolyLevel 第二式 | (C−C₂)Δ=16(16C₂−C)Δ₂ | 0<q<1 |
| [HalfProduct](RamanujanPi/Proof/HalfRange.lean) | 代入 u=Uq(q²⁹)、v=1/Uq(q) 后 P=0 | 0<q≤exp(−√2 π/√29) |

Lean 已完成以下推导。

1. [Discriminant](RamanujanPi/Proof/Discriminant.lean) 用 η 乘积证明 Uq(q)¹² Δ=64 Δ₂，借助模变换 S 得到 Uq(exp(−√2 π))=1。[Lambert](RamanujanPi/Proof/Lambert.lean) 用该初值和对数导数证明 Y(x)²=L 足以推出 Inversion。
2. [Jet](RamanujanPi/Proof/Jet.lean) 证明 Dx=x(1−x)L，且 q 从右趋于 0 时 x 和 DL 都趋于 0。[Flux](RamanujanPi/Proof/Flux.lean) 比较 Y(x) 和 √L 的一阶系统，用边界极限确定比值。[Euler](RamanujanPi/Proof/Euler.lean) 将充分条件写成 8 L D²L−12(DL)²=3x(1−x)L⁴。
3. [Doubling](RamanujanPi/Proof/Doubling.lean) 和 [AxisE2](RamanujanPi/Proof/AxisE2.lean) 证明 L 确实是 mathlib 的两个 E₂ 值的线性组合。由表中前三式得到 C=(1+3x)L²、C₂=(1−3x/4)L²，再由 [System29](RamanujanPi/Proof/System29.lean) 的一阶方程组推出上述 Euler 方程。
4. 对满足 T(u)T(v)=29 的任意正数，交换 u、v 保持曲线方程不变。可令 T(v)≤√29，故 q=N(1/v) 落入表中最后一行的区间。这一步在已知 Inversion 时将 HalfProduct 接到 ModularEquation。

[整数诊断](Checks/flux_series.py) 以除数和构造 A、C，按整数卷积核验表中前三式和 Euler 方程的 q⁰ 至 q⁵¹² 项。该检查没有证明余项消失。后续用模形式消项界时，还需证明变换律、尖点正则性和消项界本身。

[AxisE4](RamanujanPi/Proof/AxisE4.lean) 已将 C 具体取为 1+240 Σ σ₃(n) qⁿ，并用 mathlib 的 Bernoulli 展开证明它等于虚轴上的 E₄。更具体的入口为 of_axis_half，三个参数依次为 RamanujanD eis4、AxisIdentities（含两式）、HalfProduct。其中导数关系和第一条权四关系已在下游模块完成。

## 两条已证明的级数恒等式

固定 0<q<1，令 fₙ=qⁿ/(1−qⁿ)，S=Σ n fₙ，T₃=Σ n³ fₙ，O=Σ_{n 奇} n fₙ。所有指标从 1 开始。

- [RamanujanD](RamanujanPi/Proof/RamanujanD.lean) 无条件证明 ramanujanD_eis4。核心等式是 2S²+Σ n² fₙ²=Σ(5n³−6n²+n)fₙ/6。[Convolution](RamanujanPi/Proof/Convolution.lean) 使用 fₘfₙ=fₘ₊ₙ(1+fₘ+fₙ) 和权 m²+mn+n²。[Absolute](RamanujanPi/Proof/Absolute.lean) 证明可求和，[Triangles](QSeries/Triangles.lean) 和 [CancelGrid](RamanujanPi/Proof/CancelGrid.lean) 消去上下三角的贡献，[Stripes](RamanujanPi/Proof/Stripes.lean) 按 m+n 重排。[EisensteinJet](RamanujanPi/Proof/EisensteinJet.lean) 负责逐项求导和除数和转换。
- [LevelFour](RamanujanPi/Proof/LevelFour.lean) 无条件证明 weight_four。取 ε(n)=n mod 2，[ParityKernel](RamanujanPi/Proof/ParityKernel.lean) 将权换为 (m ε(n)+n ε(m))²。[ParityGrid](RamanujanPi/Proof/ParityGrid.lean) 和 [ParityLines](RamanujanPi/Proof/ParityLines.lean) 给出 12O²=T₃(q)+4T₃(q²)−O，再代入 L=1+24O 即可。

## 从两个前提降至一个

1. DiscIdentity 要求 (C−C₂)Δ=16(16C₂−C)Δ₂。令 F=(C−C₂)/240，G=(16C₂−C)/15，已证明的权四关系给出 L²=G+64F。目标等价于 64F=G Uq(q)¹²。已用 3DG=(A−L)G 及 6DL=AL+2L²−3G 比较两边的导数，再用 q 从右趋于零时的首项确定比例。四次多项式的平移与求和已分别在 [DeltaKernel](RamanujanPi/Proof/DeltaKernel.lean) 和 [DeltaLines](RamanujanPi/Proof/DeltaLines.lean) 证明。后续证明见下文。
2. [HalfProduct](RamanujanPi/Proof/HalfRange.lean) 是独立的 29 次乘积恒等式。后文通过隐函数、局部唯一性和解析延拓证明。

## 无条件反演定理

[Inversion](RamanujanPi/Proof/Inversion.lean) 证明 disc_identity 和 inversion。对所有 s>0，Uq(N(s))=s。证明不需要假设 29 次关系。

- [DeltaBound](RamanujanPi/Proof/DeltaBound.lean)、[DeltaGrid](RamanujanPi/Proof/DeltaGrid.lean)、[DeltaSum](RamanujanPi/Proof/DeltaSum.lean) 用四次权重和奇偶分解证明导数级数的求和公式。
- [DeltaDeriv](RamanujanPi/Proof/DeltaDeriv.lean) 建立逐项微分并证明 G′(0)=−16、L′(0)=24。[DeltaEquation](RamanujanPi/Proof/DeltaEquation.lean) 得到 G 和 L 的一阶微分方程。
- [DeltaRatio](RamanujanPi/Proof/DeltaRatio.lean) 证明 L²−G>0 且 G·Uq¹²/(L²−G) 的导数为零。分子和分母各自除以 q 后都趋于 64，故商恒为一。结合 Δ 的乘积表达得到 DiscIdentity，进而推出反演。

## 29 次方程的代数检验

记 X=√Uq(q)，Y=√Uq(q²⁹)。将原曲线乘以 (XY)¹⁵ 得到 F(X,Y)。[多项式检查](Checks/schwarzian.py) 用整数系数运算验证下述整除性。令 D=Fᵧ∂ₓ−Fₓ∂ᵧ，V(z)=1/(2z²)−216z²²/(1+z²⁴)²。将 Schwarzian 导数 S_D(z)=D³z/Dz−3(D²z/Dz)²/2 代入 S_D(X)+V(X)(DX)² 与 S_D(Y)+V(Y)(DY)²，交叉相乘后的差可被 F 整除。残差有 2010 项，商有 1510 项，余式为零。这是探索阶段的独立代数检查。最终证明使用另一份基于归一化曲线的证书。

[CurveXY](RamanujanPi/Proof/CurveXY.lean) 已在 Lean 中验证 F 只有 34 个单项式的显式展开和 F(X,X²⁹Z)=X³⁰ branchXY(X²⁴,Z)。[WeberProduct](RamanujanPi/Proof/WeberProduct.lean) 用正平方根将 F=0 接到原命题，并验证 branchXY(0,Z)=1−128Z 的根为 1/128、导数为 −128。[BranchLimit](RamanujanPi/Proof/BranchLimit.lean) 证明真实乘积 Y/X²⁹ 在 q→0⁺ 时趋于 1/128。后面用微分系统的唯一性识别真实乘积与候选分支。

已在 X=0 附近构造正则隐函数 Z，并给出了比较它和真实乘积的唯一性判据。从局部到所需区间的实解析延拓已经完成。最终使用的是下面的归一化整除证书。

## 从局部等式到完整公式

[ProductAnalytic](RamanujanPi/Proof/ProductAnalytic.lean) 证明 A(q)=∏(1+qⁿ) 在 0<q<1 上解析。[Continuation29](RamanujanPi/Proof/Continuation29.lean) 对 s=log q<0 使用解析函数唯一性。只要在充分小的正 q 上证明 F(X,Y)=0，就能推出 Formula。

[Regular29](RamanujanPi/Proof/Regular29.lean) 给出不带分数幂的局部目标。令 t(q)=64q A(q)²⁴，Z(q)=A(q²⁹)/(128 A(q)²⁹)，R(q)=branchXY(t(q),Z(q))。已证 R 在零点解析、R(0)=0，以及 F(X,Y)=X³⁰R(q)。因此证明 R 在零点右侧恒为零就够了。[Order29](RamanujanPi/Proof/Order29.lean) 也给出等价的充分条件，即对每个 n≥1 证明 R⁽ⁿ⁾(0)=0。任何固定有限项检查都还不够。

## 比较真实乘积和代数分支

[Schwarzian29](RamanujanPi/Proof/Schwarzian29.lean) 与 [Scale29](RamanujanPi/Proof/Scale29.lean) 已证明以下系统对 X=√Uq、K=L/24、M=DL/L 成立，也对 X(q²⁹)、29K(q²⁹)、29M(q²⁹) 成立。

- DX=XK
- DK=KM
- DM=M²/2+216X²⁴K²/(1+X²⁴)²

[FirstIntegral](QSeries/FirstIntegral.lean) 已证明若 Dr=rw、Dw=w²/2，且 q→0⁺ 时 r→29、w→0，则 r 在零点右侧恒为 29。证明利用 w/√r 的导数为零。

[Reparam29](RamanujanPi/Proof/Reparam29.lean) 给候选分支 y、k、m 定义 p=nome(y²)，由 inversion 得 X(p)=y。取 r=k/K(p)，w=m−rM(p)。已证明 Dp=pr、Dr=rw、Dw=w²/2。[ParamLimit](RamanujanPi/Proof/ParamLimit.lean) 由 y/X²⁹→1/128 推出 p/q²⁹→1。

[Unique29](RamanujanPi/Proof/Unique29.lean) 证明 actual_initial 和 unique29。任何满足系统、在 0 右侧为正且满足 y/X²⁹→1/128、k→29/24、m→0 的分支都与 X(q²⁹) 在 0 右侧局部相等。由此 of_curve_solution 给出另一条通向 Formula 的路径。

[Implicit29](RamanujanPi/Proof/Implicit29.lean) 已在 (0,1/128) 附近对 B(t,z)=branchXY(t,z)=0 应用隐函数定理。解析分支 z(t) 给出 y=X²⁹ z(X²⁴)，并已验证曲线关系、正性、首项。[BranchJets](RamanujanPi/Proof/BranchJets.lean) 和 [BranchEquation](RamanujanPi/Proof/BranchEquation.lean) 将导数与初值检查化为一个局部等式。令 H=29+24t z′/z、J=24t H′/H、s=t²⁹z²⁴、φ(t)=216t/(1+t)²。这里使用的等式是 φ(t)+24t J′=J²/2+φ(s)H²。

## 通分与多项式证书

[Clear29](RamanujanPi/Proof/Clear29.lean) 已验证通分。[PolynomialGoal](RamanujanPi/Proof/PolynomialGoal.lean) 已将通分公式接到真实偏导数。B 是具有 34 个整数单项式的显式二元多项式。在 z=z(t) 上定义 U=Bₜ、V=B_z、P=zV、N=29P−24tU。对二元多项式 f，沿曲线的算子为 𝒟f=24t(V fₜ−U f_z)，由隐函数关系 U+z′V=0 可得它等于 24tV 乘沿分支的导数。再令 A=(𝒟N)P−N(𝒟P)、C=VPN。

[整数证书脚本](Checks/branch_certificate.py) 对以下残差在 ℤ[t,z] 中做了除法和反向乘法。2,557 项的残差等于 B 乘 1,984 项的商。

```text
432 t V C² (1+s)² + 2(1+t)²(1+s)² ((𝒟A)C − A(𝒟C))
− (1+t)²(1+s)² V A² − 432 s (1+t)² V³ N⁴
```

## Lean 内核如何验证整除性

[生成器](Checks/generate_packed.py) 将曲线 B 和商 Q 写成 [PackedData](RamanujanPi/Proof/PackedData.lean) 中的二元整数表达式。Lean 根据 B 重新计算形式偏导和残差，对差式 residual − B Q 做以下检查。

1. [Radix](PolyCert/Radix.lean) 证明带符号数字的消去定理。若系数绝对值之和小于基数 b，按 b 的幂加权的整数和为零，则把每个幂次换成任意实数权重仍为零。证明按指数归纳，允许多个单项式具有相同指数。
2. [Packed](PolyCert/Packed.lean) 将 tⁱzʲ 编为 b^(i+352j)。验证所有 i<352 后，取模和整除就能恢复 i、j。表达式的加法和乘法保留实数求值与整数编码之间的关系。
3. [CertExpr](PolyCert/CertExpr.lean) 的 check_sound 证明布尔检查的可靠性。取 b=2²⁵⁶，[PackedProof](RamanujanPi/Proof/PackedProof.lean) 使用 Lean 的 `decide +kernel` 同时核验次数界、绝对值总和界和最终整数等于零。由此证明任意实数 t、z 上 residual(t,z)=B(t,z)Q(t,z)。计算在 Lean 内核中完成，Python 产生的商无需预先信任。
4. [CertDeriv](RamanujanPi/Proof/CertDeriv.lean) 对表达式归纳证明形式偏导的链式法则。[CertBridge](RamanujanPi/Proof/CertBridge.lean) 检查 B 的显式展开等于 branchXY，并将形式偏导与隐函数上的实际导数对齐。最后 [Ramanujan1103](RamanujanPi/Proof/Ramanujan1103.lean) 代入 B=0 得到 residue，调用 of_polynomial_goal 证明 ramanujan_1103。
