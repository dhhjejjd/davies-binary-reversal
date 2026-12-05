# 二元输入 DFAO 的反转复杂度

Sylvie Davies 在 CIAA 2018 论文末尾的第 2 个问题中问，二元输入、$n\ge7$ 个状态、$3\le k<n$ 个输出时，推论 3 给出的反转复杂度下界是否最优。[原论文](https://arxiv.org/abs/1705.07150)

取 $L<M$ 为和等于 $n$ 的最近互素分拆，记 $F_k(a,b)$ 为完全二部图 $K_{a,b}$ 的正常着色数，颜色有标号。Davies 构造的值为

$$D(n,k)=k^n-F_k(L,M)+
\begin{cases}M,&k=3,\\ LM,&k\ge4.\end{cases}$$

[基础证明](proof.zh.md) 给出任意机器的上界，在下列各情形与构造相等：$k=3,4$；$n$ 为奇数或 $4\mid n$；$7\le n\le127$；以及每个固定 $k$ 的充分大 $n$。基础稿记录的是第一阶段的结论。

[补充证明](extensions.zh.md) 排除了两个不相交的 $K_{s,s+1}$。[孤立点图的证明](isolated-vertex.zh.md) 给出 $kF_k(x+1,x+2)\ge F_k(x,x+4)$（任意 $k\ge5,x\ge63$），排除最后一类图。三部分合起来得到 $R(n,k)=D(n,k)$，适用于所有 $n\ge7,\ 3\le k<n$。

Lean 已对全部上述参数证明达到 $D(n,k)$ 的见证存在，具体定理为 [attained_lower_bound](GeneratedWitness.lean)。[一般上界接口](UpperInterface.lean) 已将任意机器的分类接到最终定理。完整的 Lean 证明仍须在全部参数上验证该接口的四组整数不等式。

## 复核

在仓库根目录运行：

```sh
python verify.py
python check_components.py
lean TwoBlocks.lean
python palette_certificate.py
lean PaletteCertificate.lean
```

Python 程序仅使用标准库。前两个分别检查 7,744 组参数下的 18,485,237 条分类不等式，以及 24,328 次小图计数（去重后 1,510 项）。第三个检查五至三十九色的 5,123 个分部求和证书。

Lean 工程使用 Lean 4.33.1 和固定版本的 mathlib。首次构建可运行 `lake exe cache get` 获取 mathlib 的编译缓存，然后运行 `lake build`。已形式化的定理、计算证书的信任范围和最终定理的缺口见[形式化进度](formalization.zh.md)。本文为未经独立同行评审的研究证明稿。
