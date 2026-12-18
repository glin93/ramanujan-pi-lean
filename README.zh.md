[![拉马努金的 1103 级数与 Lean 4 形式化证明](docs/ramanujan.png)](AuditFinal.lean)

<p align="center">
  <a href="AuditFinal.lean"><b>定理原文</b></a> ·
  <a href="#复现"><b>复现</b></a> ·
  <a href="PROOF.md"><b>数学路线</b></a> ·
  <a href="paper/what-survives.pdf"><b>论文</b></a> ·
  <a href="README.md"><b>English</b></a>
</p>

[Ramanujan1103.lean](RamanujanPi/Proof/Ramanujan1103.lean) 给出无前提的定理 `ramanujan_1103 : RamanujanPi.Formula`。它同时证明级数收敛及其和。等价的教科书形式由 `ramanujan_1103_textbook` 给出。

$$
\frac{1}{\pi}=\frac{2\sqrt{2}}{9801}
\sum_{n=0}^{\infty}\frac{(4n)!\,(1103+26390n)}{(n!)^4\,396^{4n}}.
$$

[AuditFinal.lean](AuditFinal.lean) 独立写出阶乘、常数与 `HasSum` 结论，直接使用主定理作为证明。可据此核对 [Formula](RamanujanPi/Target.lean) 和 [term](RamanujanPi/Series.lean) 的定义。

## 证明架构

[![QSeries 和 PolyCert 支撑主证明，AuditFinal 核对阶乘形式结论](docs/architecture.png)](PROOF.md)

图中两侧的库可以单独使用。中间的级数和周期论证属于主工程。封面上的 29 重旋转对称图案对应证明中的 29 次 Weber 模方程。

| 模块 | 用途 | 示例 |
|---|---|---|
| [`QSeries`](QSeries.lean) | Abel 平均、二重级数拆分、第一积分 | [Abel 极限](examples/Abel.lean) |
| [`PolyCert`](PolyCert.lean) | 交换环上的二元多项式证书 | [平方差](examples/Check.lean) |
| [`RamanujanPi`](RamanujanPi.lean) | 从同一定理取出收敛性和精确和值 | [调用主定理](examples/Use.lean) |

## 复现

当前主分支只需 Lean、mathlib 和其常规依赖。安装 elan 和 Git 后在根目录执行。

~~~sh
lake build
lake env lean AuditFinal.lean
~~~

独立使用可选 <code>import PolyCert</code>、<code>import QSeries</code> 或
<code>import RamanujanPi</code>。运行 <code>sh replay-final.sh</code> 可按模块从导入环境重放。
论文实验与原始决策记录对应 [v1.0.0](https://github.com/glin93/ramanujan-pi-lean/tree/v1.0.0)。
[英文说明](README.md) 列出独立示例、审计和贡献流程。

## 证明要点

[数学路线与源码索引](PROOF.md) 逐步解释证明。归一化后的目标由超几何级数、Clausen 恒等式、Wronskian 关系与 Weber 特殊点导出。两组二重级数卷积和四次权重恒等式给出无穷乘积反演。29 次模方程通过解析隐函数、微分系统的局部唯一性和解析延拓证明。

最后的代数步骤用 34 项曲线多项式和 1,984 项商验证含 2,557 项的残差。Python 负责寻找商和生成表达式。Lean 在 [PackedProof](RamanujanPi/Proof/PackedProof.lean) 内使用 `decide +kernel` 检查大整数编码，借助 [check_sound](PolyCert/CertExpr.lean) 得到任意实数上的多项式恒等式。有限级数检查只用于诊断。

## 依赖与范围

主工程自行证明所需的 [Clausen 特例](RamanujanPi/Clausen.lean) 和
[超几何方程](RamanujanPi/Gauss.lean)。旧版依赖和数据来源见 [NOTICE](NOTICE)。
