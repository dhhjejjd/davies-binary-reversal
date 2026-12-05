# Lean 形式化说明

[最终定理](CrossArithmetic.lean) `Davies.optimal` 对任意自然数 $n,k$，从 $7\le n$、$3\le k<n$ 推出 `Davies.Optimal n k`。该命题在 [Reversal.lean](Reversal.lean) 定义，同时要求任意合格机器的反转具有指定上界、且至少一台合格机器的反转精确达到该界。合格机器使用二元字母表、具有可达的 $n$ 个状态、输出满射到 $k$ 个颜色，其原函数的最小机器大小为 $n$。同文件的 `upper_bound` 将上界扩展到原机器含冗余状态的情形。

| 文件 | 已编译的结论 |
| --- | --- |
| [Reversal.lean](Reversal.lean) | 从读词语义构造反转机器，证明其正确性，并将可达输出函数轨道单射到任何反转实现的状态类型。 |
| [OrbitCard.lean](OrbitCard.lean) | `exact_reverse_size` 把轨道的实际有限基数确定为反转函数的最小状态数。`optimal_iff_cardinal` 双向归约到轨道上界和达到该界的见证。证明双置换、双奇异和混合生成元的三种初步上界。混合上界中，置换补回项是置换在有限对称群中的阶。 |
| [Witness.lean](Witness.lean) | 若轨道覆盖两侧共享颜色的所有映射，则任意两个不同状态都可区分；在可达性与分区大小假设下推出原机最小。若另已知正常着色部分的轨道大小 $G$，则轨道大小精确等于 $k^n-F_k(l,m)+G$。 |
| [Bipartite.lean](Bipartite.lean)、[TwoBlocks.lean](TwoBlocks.lean) | 证明目标公式使用的可执行计数等于两侧异色的函数对的基数。由着色单射得到 `two_block_count`，对全部 $k$ 和 $s\ge1$ 成立。 |
| [Surjections.lean](Surjections.lean) | 满射递推的值等于真正的满射函数集基数。按左侧实际调色板分拆，得到 `bipartite_palette_sum`，将图计数接到满射求和式。 |
| [PaletteMoments.lean](PaletteMoments.lean) | 满射序列的交叉乘积不等式，二项权重的中心二阶矩，以及乘上两侧满射权重后的 `palette_variance`。另有对称延拓恒等式和给定矩约束后的组内盈余不等式。 |
| [PaletteCertificate.lean](PaletteCertificate.lean)、[SmallPalette.lean](SmallPalette.lean) | 分部求和与后缀非负证书。`isolated_small` 对全部 $5\le k<40$、$x\ge63$，直接证明 $F_k(x,x+4)\le kF_k(x+1,x+2)$。该定理从真实的二部图计数出发，经过满射展开、同底数归组和分部求和；指数 $x$ 无上界。 |

## 证明依赖

[Balance.lean](Balance.lean) 证明固定总顶点数的完全二部图平衡引理、最近互素分拆的算术性质，以及补回项计入后的 `coprime_split_bound`。三输出的证明使用精确公式，分别处理染色数与较长循环长度的变化。[CoprimeCycles.lean](CoprimeCycles.lean) 的 `coprime_machine_bound` 处理两个互素循环用尽所有状态、另一个字母跨循环合并一对点的机器。定理输入是一组逐字母循环坐标；中国剩余定理确定整张碰撞图，轨道计数给出到 `constructionSize` 的上界。在三输出情形，正常着色必有一侧单色，纯置换贡献至多为较长循环长度。

[ResidueCycles.lean](ResidueCycles.lean) 将跨循环碰撞推广到任意两个覆盖全体状态的循环。若循环长度为 $a,b$，令 $g=\gcd(a,b)$。从合并点的相对偏移出发，广义中国剩余定理给出 $g$ 个完全二部块。逐块限制与拼接着色给出正常着色数 $F_k(a/g,b/g)^g$，纯置换至多补回 $\operatorname{lcm}(a,b)$ 项。取 $a=2s,b=2s+2$ 后，`two_block_machine_bound` 直接给出 $s\ge32,k\ge5$ 时的机器上界，只依赖 Lean 的标准公理。

孤立点图的比较已对所有 $k\ge5,\ x\ge63$ 完成形式化。[GroupCounting.lean](GroupCounting.lean) 的 `gain_decomposition` 将两张图的真实着色数之差按公共子图的总用色数精确分组。[PaletteGroups.lean](PaletteGroups.lean) 的 `large_group_gain` 由方差界和左右对称性证明六色及以上各组的总盈余下界，亦包括空组。[IsolatedLarge.lean](IsolatedLarge.lean) 证明六色组足以支付所有较小组的损失；其中 `isolated_large` 只使用 Lean 的标准公理，`isolated_count` 将它与已有的小调色板证书合并。最后，`Davies.exceptional_bounds` 将两张例外图各自的纯置换补回项计入，直接比较所得上界与 `constructionSize`。

[CycleInterface.lean](CycleInterface.lean) 从置换本身提取坐标。选定状态 $q$ 后，第 $i$ 个坐标对应 $\pi^i(q)$，坐标长度是 $q$ 的最小正周期。若合并点所属的两个循环互异且覆盖所有状态，便可直接调用互素循环分支或双块例外分支的机器上界。固定点也有长度为一的坐标。

[ConcreteWitness.lean](ConcreteWitness.lean) 采用 [Krawetz 第 3.3.2 节](https://cs.uwaterloo.ca/~shallit/krawetz.pdf#page=37) 给出的两个转移和 [Davies 第 3 节](https://arxiv.org/pdf/1705.07150) 的输出构造思路，取最近互素分拆的两侧为状态集。左侧实际颜色数取三色时的 $1$，其余情形取 $t=\min(l,k-2)$。每侧依次使用自己的颜色，余下位置重复该侧最后一种颜色。代码给出到每个状态的词，并为每种颜色选出避开右侧末点的代表。将任一跨侧共享颜色的映射与代表选取复合，得到跨侧合并且像遗漏右侧末点的变换。纯置换词的计数使用每个非单色侧唯一出现的首色辨别旋转相位；三色时得到至少 $m$ 种，四色及以上得到至少 $lm$ 种。与互素双循环机器上界合并，得到最近分拆的精确值。

### 一般下界

[GeneratedWitness.lean](GeneratedWitness.lean) 的 `attained_lower_bound` 对每个 $n\ge7$、$3\le k<n$ 证明存在合格机器，其反转复杂度恰为 $D(n,k)$。这给出了 `Davies.Optimal` 的存在性一半。定理只取参数范围为假设，两个具体生成元的生成性在工程内证明。该下界来自 Davies 推论 3；生成元见 Krawetz 第 3.3.2 节。

写 $l,m$ 为互素的左右循环长度，$2\le l<m$。删去右循环末点后的状态集记为 $S$，左首点记为 $c$。令 $L$ 为左循环；在右循环中用 $c$ 替换删去的末点，得到 $m$ 循环 $R$。两循环的支撑恰在 $c$ 相交。下面的乘积从右向左作用。

1. 中国剩余定理给出两个输入词。第一个是 $\alpha$ 的幂，在左侧前进一格，在右侧不动，故在 $S$ 上实现 $L$。第二个先令左侧不动、右侧前进一格，再读 $\beta$，实现 $TR$。若 $l>2$ 且 $m$ 为奇数，$T$ 交换左侧第二、第三点；其余情形 $T=1$。输入词只要求最终将 $S$ 映回自身。能实现的置换构成群，因为有限阶置换的逆是其非负次幂。
2. 记 $x=Lc$。当 $T\ne1$ 时，它与 $R$ 不交，于是 $(TR)^m=T$。由此得到 $R$；用 $L^{-1}$ 共轭 $T$ 得换位 $(c\ x)$。当 $l=2$ 时，$L$ 本身就是所需换位，$TR=R$。
3. 剩下 $m$ 为偶数且 $T=1$ 的情形。置 $t=(x\ c)$。由于 $L$ 在 $R$ 的支撑上与 $t$ 一致，$LRL^{-1}=tRt$。故群中含 $(tR)^2=(LRL^{-1})R$。置换 $tR$ 把 $x$ 插到 $R$ 的循环中，周期为 $m+1$。这个周期是奇数，取平方的 $(m/2+1)$ 次幂就得到 $tR$，再右乘 $R^{-1}$ 得到 $t$。此推导在 [WitnessGroup.lean](WitnessGroup.lean) 和 [OverlapCycles.lean](OverlapCycles.lean) 中核验。
4. 在每种情形下，用 $L$ 的幂共轭 $(c\ x)$ 即得全部左侧相邻换位。用 $R$ 的幂共轭同一换位，因 $R$ 固定 $x$，可用换位把每个右侧点与 $x$ 相连。两组换位连通整个 $S$，故实现全部置换。
5. 词 $\beta^2$ 在 $S$ 上把 $c$ 送到右首点并固定其他状态。共轭给出任意指定的单点合并；逐个原像类合并，再置换各类代表，即可实现任意 $S\to S$。[WitnessNormalization.lean](WitnessNormalization.lean) 将这一结论接到跨侧合并与遗漏点的条件。[GeneratedWitness.lean](GeneratedWitness.lean) 分别给出全变换幺半群、`WitnessGeneration` 和无条件下界。

### 任意机器的上界

设一个字母为置换 $\pi$，另一个合并 $u\ne v$。碰撞图的边是 $\{\pi^i u,\pi^i v\}$。对任意 $k>0$，两类轨道的正常着色数如下。

| 碰撞点的位置 | 参数 | 正常着色数 |
| --- | --- | --- |
| 同一长度 $a$ 的循环，沿循环相距 $d$ 步 | $g=\gcd(a,d),\ t=a/g,\ h=n-a$ | $k^h((k-1)^t+(-1)^t(k-1))^g$ |
| 长度分别为 $a,b$ 的两个循环 | $g=\gcd(a,b),\ h=n-a-b$ | $k^h F_k(a/g,b/g)^g$ |

同循环时，步长 $d$ 把循环分成 $g$ 个分量。$t=2$ 的每个分量是一条边，公式仍成立。跨循环时，每个分量是一个完全二部图。其余 $h$ 个状态都是碰撞图的孤立点，各自可自由着色。轨道与着色之间的对应见 [CollisionClassification](CollisionClassification.lean)、[RingComponents](RingComponents.lean) 和 [RingCounting](RingCounting.lean)。

孤立点在纯置换词中仍可运动。令 $r$ 为 $\pi$ 限制在这 $h$ 点上的阶，则整个置换的阶在两行中分别为 $\operatorname{lcm}(a,r)$ 和 $\operatorname{lcm}(a,b,r)$。[CollisionOrder](CollisionOrder.lean) 证明这两个等式。[MixedBound](MixedBound.lean) 用 $h$ 的整数分拆各部分乘积的最大值控制 $r$，约定空分拆的乘积为一。用 $k^n$ 减去表中计数，再加上纯置换词可补回的着色数上界，即得机器上界。三色跨循环且 $g=1,\ h\le1$ 时，补回量至多为 $\max(a,b)$。[SmallOutside](SmallOutside.lean) 还将单孤立点例外图的比较接入具体机器。

[UpperInterface](UpperInterface.lean) 的 `optimal_of_numerical_upper` 证明，对 $7\le n,\ 3\le k<n$，给定 `NumericalUpper n k` 即得 `Optimal n k`。该前提只有四组整数不等式，分别对应双置换、双奇异字母、同循环碰撞、跨循环碰撞；其中双奇异字母的统一上界见 [SingularPair](SingularPair.lean)。[同循环算术](CycleArithmetic.lean) 证明前三组比较。[跨循环算术](CrossArithmetic.lean) 证明第四组，并构造无附加前提的 `numerical_upper`。各分支的整数界、归纳基和计算证书的范围见[四组算术上界](arithmetic.zh.md)。

### 生成元的奇偶条件

用 $l$ 表示左循环长度，$m$ 表示右循环长度。Krawetz 的第二个生成元在 $l>2$ 且 **$m$ 为奇数** 时交换左侧第二、第三个状态。旧版本错误地检查了 $l$ 的奇偶性。这个差异在 $n=7$ 已经改变转移幺半群。

按 $0,\ldots,6$ 编号，旧版在分拆 $(3,4)$ 上遗漏映射 $[0,2,1,3,4,5,0]$。它合并 $0,6$ 且遗漏 $6$。从六点集 $S=\{0,\ldots,5\}$ 出发，若一个词在 $S$ 上保持单射，每一步都留下唯一空位。将每次限制映射补成七点置换（把 $6$ 映到空位），其符号在空位为 $4,6$ 时为正，在空位为 $3,5$ 时为负。循环字母沿右循环移动空位并反转符号。旧版奇异字母只有在空位为 $3$ 时才保持单射，此时空位移至 $6$，符号也反转。目标映射在 $S$ 上是换位 $(1\ 2)$，空位为 $6$，符号矛盾。[GeneratorParity.lean](GeneratorParity.lean) 对任意长度的词归纳证明这一反例。

[SevenWitness.lean](SevenWitness.lean) 对分拆 $(3,4)$ 给出实现六点集上全部十五个换位的具体二元词；Lean 按转移定义核对词的作用，并以换位生成对称群的归纳定理推出全部置换。由此 `Seven.attained` 在 $n=7,\ 3\le k<7$ 无附加假设地给出达到构造值的机器。这是已知下界的形式化实例。

Python 核验与纸笔引理未作为 Lean 公理导入。有限计算使用 `native_decide`，依赖 Lean 原生编译器；相应定理的 `#print axioms` 输出列出其计算依赖。数学归纳、有限集重排、单射以及分部求和在 Lean 内证明。仓库根目录的 `lake build` 构建目前列出的所有模块。
