# Lean 形式化进度

最终目标是对任意自然数 $n,k$，从 $7\le n$、$3\le k<n$ 推出 `Davies.Optimal n k`。该命题在 [Reversal.lean](Reversal.lean) 定义，同时要求任意合格机器的反转具有指定上界、且至少一台合格机器的反转精确达到该界。合格机器使用二元字母表、具有可达的 $n$ 个状态、输出满射到 $k$ 个颜色，其原函数的最小机器大小为 $n$。目前工程没有上述全称定理的 Lean 证明。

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

从 `optimal_iff_cardinal` 推出最终结论仍需要两个全称论证。

1. 对上界，还要从一般置换提取循环坐标，完成同循环碰撞及碰撞循环以外尚有其他状态时的分类和计数，证明其余普通情形的缺额界，并把有限核验与分类接通。两种例外图的数值比较已完成。双块图已有给定循环坐标的机器上界，单孤立点图仍需接到机器转移。一般非互素双循环已有轨道上界，其余参数仍须与构造值比较。
2. 对下界，还要给出 Davies 的具体二生成元和输出映射，证明可达性、轨道覆盖和纯置换补回数，并在已验证的最近互素分拆上实例化。`witness_minimal` 与 `witness_count` 给出这些性质的后果，不能替代具体构造。

Python 核验与纸笔引理未作为 Lean 公理导入。有限计算使用 `native_decide`，依赖 Lean 原生编译器；相应定理的 `#print axioms` 输出列出其计算依赖。数学归纳、有限集重排、单射以及分部求和在 Lean 内证明。仓库根目录的 `lake build` 构建目前列出的所有模块。
