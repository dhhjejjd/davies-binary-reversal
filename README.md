# 二元输入 DFAO 的反转复杂度

Sylvie Davies 在 CIAA 2018 论文末尾的第 2 个问题中问，二元输入、$n\ge7$ 个状态、$3\le k<n$ 个输出时，推论 3 给出的反转复杂度下界是否最优。[原论文](https://arxiv.org/abs/1705.07150)

取 $L<M$ 为和等于 $n$ 的最近互素分拆，记 $F_k(a,b)$ 为完全二部图 $K_{a,b}$ 的正常着色数，颜色有标号。Davies 构造的值为

$$D(n,k)=k^n-F_k(L,M)+
\begin{cases}M,&k=3,\\ LM,&k\ge4.\end{cases}$$

[基础证明](proof.zh.md) 给出任意机器的上界，在下列各情形与构造相等：$k=3,4$；$n$ 为奇数或 $4\mid n$；$7\le n\le127$；以及每个固定 $k$ 的充分大 $n$。基础稿记录的是第一阶段的结论。

[补充证明](extensions.zh.md) 排除了两个不相交的 $K_{s,s+1}$。[孤立点图的证明](isolated-vertex.zh.md) 给出 $kF_k(x+1,x+2)\ge F_k(x,x+4)$（任意 $k\ge5,x\ge63$），排除最后一类图。三部分合起来得到 $R(n,k)=D(n,k)$，适用于所有 $n\ge7,\ 3\le k<n$。

[最终定理](CrossArithmetic.lean) `Davies.optimal` 对每一组 $n\ge7,\ 3\le k<n$ 证明上述等式。`Davies.upper_bound` 给出任意可达且输出满射的二元机器的上界，允许原机器有冗余状态。[见证定理](GeneratedWitness.lean) 给出达到该值的最小机器。[四组算术上界](arithmetic.zh.md) 记录同循环、双置换、双奇异与跨循环情形如何合并。

[原问题与内核审查](audit.zh.md) 核对推论 3 的分拆最大值与可达机器的量词。`#print axioms Davies.optimal` 仅列出 `propext`、`Classical.choice`、`Quot.sound`。

## 复核

在仓库根目录运行：

```sh
lake build
python check_arithmetic.py
python verify.py
python check_components.py
python palette_certificate.py
```

Python 程序仅使用标准库。[算术证书复核](check_arithmetic.py) 通过前向差分、两侧颜色类的集合分拆独立复核四个多项式初值、372 组小状态数参数和 1,920 组单孤立点参数。其余三个程序依次复核原稿的 18,485,237 条分类不等式、24,328 次小图计数，以及五至三十九色的 5,123 个分部求和证书。

Lean 工程使用 Lean 4.33.1 和固定版本的 mathlib。首次构建可运行 `lake exe cache get` 获取 mathlib 的编译缓存，然后运行 `lake build`。定理的依赖关系与有限计算使用的信任假设见[形式化说明](formalization.zh.md)。本文为未经独立同行评审的研究证明稿。
