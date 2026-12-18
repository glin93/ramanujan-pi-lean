# Ramanujan 的 1103 公式 · Lean 4

[Ramanujan1103.lean](Checks/Ramanujan1103.lean) 给出无前提的定理 `ramanujan_1103 : RamanujanPi.Formula`。它同时证明级数收敛及其和。等价的教科书形式由 `ramanujan_1103_textbook` 给出。

$$
\frac{1}{\pi}=\frac{2\sqrt{2}}{9801}
\sum_{n=0}^{\infty}\frac{(4n)!\,(1103+26390n)}{(n!)^4\,396^{4n}}.
$$

[AuditFinal.lean](AuditFinal.lean) 独立写出阶乘、常数与 `HasSum` 结论，直接使用主定理作为证明。可据此核对 [Formula](RamanujanPi/Target.lean) 和 [term](RamanujanPi/Series.lean) 的定义。

## 复现

使用 Lean 4.32.0-rc1，mathlib 固定在 `360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56`。在项目根目录运行下列命令。需要 elan、Git、Python 3.10+、curl、shasum 和 POSIX shell。本机已有专用工具链时可先执行 `source .local/env`。首次运行需要联网获取依赖和上游源码。

```sh
shasum -a 256 -c Checks/verified.sha256
sh check-bridge.sh
```

`lake build` 构建核心库。完整证明请运行上面的脚本，它会依次核对整数数据、校验外部文件、获取 mathlib 缓存、编译核心库与独立证明模块，并核验最终定理的公理列表。运行成功后可以单独复核显式公式。

```sh
lake env sh -c 'LEAN_PATH="$PWD/.local:$LEAN_PATH" lean AuditFinal.lean'
```

预期的三个最终定理都只依赖下列标准公理。

```text
'ramanujan_1103' depends on axioms: [propext, Classical.choice, Quot.sound]
'ramanujan_1103_textbook' depends on axioms: [propext, Classical.choice, Quot.sound]
'audited_ramanujan_1103' depends on axioms: [propext, Classical.choice, Quot.sound]
```

可选命令 `sh replay-final.sh` 使用当前 Lean 工具链的 leanchecker 重放 PackedProof、CertBridge 和 Ramanujan1103 三个模块，复用各自导入的环境。此步骤使用同一套 Lean 内核。完整编译审计见 [audit.txt](Checks/audit.txt)，各次策略与回退见 [DECISIONS.md](DECISIONS.md)。

## 证明要点

[数学路线与源码索引](PROOF.md) 逐步解释证明。归一化后的目标由超几何级数、Clausen 恒等式、Wronskian 关系与 Weber 特殊点导出。两组二重级数卷积和四次权重恒等式给出无穷乘积反演。29 次模方程通过解析隐函数、微分系统的局部唯一性和解析延拓证明。

最后的代数步骤用 34 项曲线多项式和 1,984 项商验证含 2,557 项的残差。Python 负责寻找商和生成表达式。Lean 在 [PackedProof](Checks/PackedProof.lean) 内使用 `decide +kernel` 检查大整数编码，借助 [check_sound](Checks/CertExpr.lean) 得到任意实数上的多项式恒等式。有限级数检查只用于诊断。

## 依赖与范围

- [ldct 的 Clausen 源码](https://github.com/ldct/lean-eval-chudnovsky/blob/4a7505195632d378c8b5cb888864b344621e1d4d/Submission/Pi/Clausen.lean) 固定在该提交。脚本先检查 SHA-256 再提取所需部分并编译。上游许可尚未确认，快照不含此源码或编译缓存。
- [Weber 系数表](https://math.mit.edu/~drew/webermodpoly/phi1_29.new) 用于产生候选曲线。最终证明直接验证显式多项式所需的数学性质。可选的 `python3 Checks/generate_packed.py` 会重新生成 Checks/PackedData.lean。
- 本项目证明上述公式，不对其他项目的形式化进度或优先权作判断。
