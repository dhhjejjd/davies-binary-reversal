# 原问题与内核依赖审查

在 $n\ge7,\ 3\le k<n$ 上，`Davies.Optimal` 的结论与 Davies 第 2 个开放问题一致。两个表述的量词和数值公式有差别。[PaperAudit.lean](PaperAudit.lean) 的 `question_two` 把可达机器的量词、推论 3 的分拆最大值和达到它的见证写在同一个定理中。[Davies 原文，第 3 节、推论 3 与第 5 节问题 2](https://arxiv.org/pdf/1705.07150)

| 核对项 | 对照结果 |
| --- | --- |
| 输入、输出及反转 | 一个词是 `List Bool`，转移是每个字母上的全函数。被计算的目标是对每个词 $w$ 取 $f(w^R)$，包括空词。状态和输出使用 `Fin n`、`Fin k` 编号。任意等势的状态集、输出集和二元字母表只需重标号；字母重标号与词反转可交换。原文在第 3 节约定输出满射。 |
| 状态复杂度 | `Computes f m` 要求一台 $m$ 状态机对所有词计算 $f$。`Complexity f m` 还要求任意实现的状态数至少为 $m$。因而上界涉及所有输入词，达到性涉及最小状态数。 |
| 可达与最小 | 推论 3 的见证是可达机器。`Eligible` 对原机多要求最小性。`upper_bound` 单独对所有可达且输出满射的 $n$ 状态机给出上界，允许冗余状态。`attained_lower_bound` 给出的达到者本身最小。把这两点合并，两个机器类的最大值相同。 |
| 分拆与计数 | 原文的 $F$ 按左侧实际用色数求和，等于两侧色集不交的着色数；Lean 的 `count_eq_graphCount` 和 `bipartite_palette_sum` 分别验证这两种表示。特别地 $F\le k^n$，公式中的自然数减法与整数差相同。原文四色及以上的 $G$ 是最小公倍数，在合法互素分拆上等于乘积。 |
| 最大值与参数域 | `corollaryValues` 保留原文的 $1<\ell<m$、$\ell+m=n$、互素性和 $G$ 的分段定义。`corollary_maximum` 既证明最近分拆属于候选集合，也证明它支配所有候选。推论 3 本身包含 $k=2$，原文已单独说明此时下界为 $2^n-1$，而极值为 $2^n$；作者讨论中的待解范围为 $3\le k<n$。$k=n$ 属于另一问题。 |

### 九项计算的替换

下表的编号按旧版 `#print axioms Davies.optimal` 中的计算来源分组。所有检查均针对原来的整数等式或不等式。

| 旧依赖 | 内核现在核验什么 |
| --- | --- |
| 1–4，$n=31,32,33,34$ 的多项式初值 | 对四个 $n$ 分别保留任意自然数 $x=k-3$。`ring_nf` 将两侧多项式正规化，`omega` 由自然数幂非负证明比较。[CycleCertificate.lean](CycleCertificate.lean) |
| 5，372 组小状态数参数 | 原判定式对全部合格的 $n,k,a,t$ 用 `decide +kernel` 归约。`KernelCounts.count_eq` 将所用点积等同于按正常着色定义的 $F$。[CycleArithmetic.lean](CycleArithmetic.lean) |
| 6，1,920 组小尺寸单孤立点参数 | 对 $2\le s<32$ 和 $4\le k<4s+2$ 核验原着色数比较，共用同一条计数正确性定理。[CrossCertificate.lean](CrossCertificate.lean) |
| 7–8，`init_mu` 与 `step_mu` | 对原有的 40 个指标和指标对，内核直接归约初值、递推式。二项系数以已证明等价的降阶乘除以阶乘求值。[SmallPalette.lean](SmallPalette.lean) |
| 9，`weights_ok` | 对每个底数 $b$ 和固定调色板大小 $i$，正的 $j=k-i$ 至多允许一项 $h=b/j$；$j=0$ 时系数为零。`fastFiber_eq` 证明压缩后的系数等于原双重求和。对 $5\le k<40$，内核核验每对相邻后缀的差等于有符号系数乘 $b^{63}$，超过最大底数的后缀为零。由望远镜求和得到原后缀表，且每个后缀非负。[SmallPalette.lean](SmallPalette.lean) |

[KernelCounts.lean](KernelCounts.lean) 的生成器提交满射数和二项系数的候选数表。Lean 验证表的边界值与每个递推格，再按行归纳证明它们等于各自的数学定义。后缀表的候选值同样只充当数据；相邻差与终端零值唯一确定每个后缀。两类表都以自然数字面量进入证明，生成器算错会使检查失败。

在两份临时副本中，分别给满射数表的初值和五色零底数处的后缀加一。第一处被初值检查拒绝，第二处被相邻差检查拒绝。

### 复核

从仓库根目录运行 `lake build`。审查模块在构建时检查分拆最大值、一般上界、达到性、`Davies.optimal` 和 `Davies.question_two` 的传递公理依赖，出现白名单以外的公理就报错。最后两条定理的输出均为：

```text
[propext, Classical.choice, Quot.sound]
```

[PaletteCertificate.lean](PaletteCertificate.lean) 中历史独立复核程序的 `allChecks` 与 `reflection` 仍使用 `native_decide`。最终证明只复用该文件中有数学证明的分部求和引理；这两个原生检查均不在最终定理的传递依赖中。
