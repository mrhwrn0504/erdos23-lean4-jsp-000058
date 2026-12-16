# Erdős Problem #23 — Lean 4.36 Formalization (`jsp-000058`)

**Repository / Project ID:** `jsp-000058`  
**Toolchain:** Lean 4.36.0 + Mathlib  
**Verification Standard:** Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).

---

## 简介 / Overview

本仓库（**`jsp-000058`**）包含 Erdős 问题 #23（每个 $n$ 阶无三角形图是否可通过删除至多 $n^2/25$ 条边变为二分图）工作区中**所有具备精确输入的可形式化数学成果、结构归约定理与精确有理数证书**的 Lean 4.36 内核验证代码。

This repository (**`jsp-000058`**) provides Lean 4.36 kernel-verified proofs for all structural reductions, graph-theoretic $\Gamma \le N^2$ bounds, barrier graphs, finite combinatorial certificate replays, and all **54/54** exact integer-scaled `LDL^T` SOS blocks of the three order-7 rational flag-algebra certificates in the Erdős #23 working set.

---

## 一键复现与公理审计 / Reproduce & Axiom Audit

```powershell
# 1. Build the library
lake build

# 2. Run forbidden-token scan + full #print axioms audit
powershell -ExecutionPolicy Bypass -File scripts/audit_axioms.ps1
```

预期结果：
- 禁用词扫描（`sorry` / `admit` / `axiom` / `opaque` / `native_decide`）：**0 命中**
- 全量 `#print axioms` 审计：`EXIT=0 BAD=0`（超过 1,000 条已注册声明，全部仅依赖 Lean 标准公理或无公理）

---

## 核心模块导览 / Key Modules

### 1. 结构图论与极小反例归约链 / Structural Reductions
- `Erdos23/Blowup.lean`, `Erdos23/GeneralBlowup.lean`: 均匀与非均匀 blow-up 不变性及 $C_5[k]$ 精确锐界 $\beta(C_5[k]) = k^2 = (5k)^2/25$。
- `Erdos23/NeighborhoodCut.lean`: 邻域割、Mantel 定理与外密度区间（$e \le 2|V|^2/25$ 与 $e \ge |V|^2/5$）。
- `Erdos23/MidDensityCuts.lean`, `Erdos23/EdgeSeededAverage.lean`: 大独立集、最大度、度乘积与边播种 $C_4$ 计数割界。
- `Erdos23/MaximalTriangleFree.lean`, `Erdos23/AndrasfaiErdosSos.lean`: 极大无三角形扩张（直径 $\le 2$）与完整 Andrásfai–Erdős–Sós 定理。
- `Erdos23/ComponentReduction.lean`, `Erdos23/SmallOrderBase.lean`: 连通分支归约与 $|V| \le 5$ / $e \le 4$ 小阶基底。
- `Erdos23/ResidualReduction.lean`, `Erdos23/ResidualStrengthening.lean`, `Erdos23/ResidualCoreProperties.lean`: 极小非二分残余核归约主定理 `erdos23_of_minimal_nonbip_residual_core`（$|V| \ge 6$、$e \ge 5$、非二分、连通、直径 $\le 2$、$(4|V|-2)/25 < \delta \le 2|V|/5$、$\alpha < 3|V|/5$、低 `homC4Count`）。

### 2. $\Gamma \le N^2$ 图论界 / LP-Q $\Gamma$ Bounds
- `Erdos23/ForestGamma.lean`: 森林最大割 $\Gamma$ 界。
- `Erdos23/EvenCycleGamma.lean`: 偶圈 $C_{2k}$ ($k \ge 2$) 全割 $\Gamma$ 界。
- `Erdos23/UnicyclicGamma.lean`: 任意挂树单圈二分图全割 $\Gamma$ 界。
- `Erdos23/PseudoforestGamma.lean`: 伪森林（单圈分支不交并）$\Gamma$ 界。
- `Erdos23/CactusMomentBridge.lean`, `Erdos23/CactusGamma.lean`: 统一仙人掌图（$q = 0, 1, 2, \ge 3$）$\Gamma$ 界。

### 3. 7 阶精确有理数旗代数证书 / Order-7 Rational Flag-Algebra Certificates
- `Erdos23/RationalLDLT.lean`: 精确有理数与整数缩放上三角 `LDL^T` 实半正定核验器（`int_ldlt_factorization_psd_triu`）。
- `Erdos23/Order7RationalCertCheck.lean` .. `Order7RationalCertCheck10.lean`: 全局证书 `cert_o7_global_10_219`（$D_2 \le 10/219$）全部 **18/18** SOS 块（含 50×50 块 `(3,0)`）。
- `Erdos23/Order7LowerTailSOS1.lean` .. `Order7LowerTailSOS6.lean`: 下尾证书 `cert_o7_lower_tail_1_25`（$D_2 \le 1/25$）全部 **18/18** SOS 块。
- `Erdos23/Order7UpperTailSOS1.lean` .. `Order7UpperTailSOS5.lean`: 上尾证书 `cert_o7_upper_tail_1_25`（$D_2 \le 1/25$）全部 **18/18** SOS 块。
- `Erdos23/Order7GlobalLHSCheck.lean`, `Erdos23/Order7TailLHSCheck.lean`, `Erdos23/Order7BasisCheck.lean`, `Erdos23/Order7Consistency.lean`: 107 图无三角形性、两两相异、边数一致性、割张量边和恒等式（$k=0\dots 5$）及严格负性验证。
- `Erdos23/Order7SamplingBridge.lean`: 有限 7 顶点嵌入抽样桥与边密度精确期望恒等式（`order7_expected_edge_density_eq`、`bipartizing_deletion_of_directed_uncut_density_le`）。

### 4. 障碍图与有限组合表 / Barrier Graph & Combinatorial Tables
- `Erdos23/ClebschGraph.lean`: 16 顶点 5-正则无三角形 Clebsch 障碍图（40 边、显式奇偶割留 8 边，$1/32 < 1/25$）。
- `Erdos23/Loc8Alignment.lean`: `loc8` 全部 48 个块根图无三角形性与坐标置换双射性。
- `Erdos23/LPQAtlasDualCertificates.lean`, `Erdos23/LPQSparseCertificateChecks.lean` 等: 4,944 份有限 LP-Q 对偶证书、10 阶 lift cache 全部 96 个分片、`loc6` 全部 10 块。

---

## 诚实边界 / Honest Scope Boundaries

- **未解决公开问题**：无条件 Erdős #23 猜想本身（`IsMinimalNonBipResidualCore H`）尚未解决。
- **连续极限与外部大表**：连续 graphon 测度极限语义与 40,207,880 个 binary64 `loc8` 浮点矩阵项不在有限 Lean 重放范围内（后者由独立精确二进有理数 Python 重放器校验）。
- **缺失原始证书的早期脚本**：恢复工作区中缺少原始浮点 LP/SDP 运行（`fa10/lp13.py`、`fa/solve_fa.py`）的精确有理数证书与 `mcdata` 源码定义。

详情见 [FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md)。

---

**Tag / Identifier:** `jsp-000058`
