# Erdős 第 23 题的 25 点情形

**最优删边数是 25。** 任意 25 点无三角形简单图都能删去至多 25 条边变成二分图。均衡放大的五边形恰好需要 25 条。Lean 已无条件证明上界和最优性。

- [4 页中文证明](manuscript/build/chinese.pdf) 说明抽九个点为何足够。
- [英文论文](manuscript/build/paper.pdf)（含完整历史摘录、声明清单、编码边界与 SHA-256 附录，[BibTeX](manuscript/references.bib)）给出计分公式、证书格式、复核算法与形式化说明。
- [Lean 主定理](../lean/Erdos23/TowerTheorem.lean) 为 `Erdos23.erdos_23_n5_sharp`。任意 25 元有限类型上的上界见 `Erdos23.N5.delete25`。
- [核验指南](Guide.md) 介绍各模块的作用与位编码。[中文细节](九点统一证明.md) 包含最大系数的手算例子。

## 最快复核

从本目录运行，只需 Python 3.10 或以上版本的标准库。

```text
python exactnine.py nine.json
```

所有 1,897 项都严格小于零，最大值为 `-2831637105965280`。[系数明细](coefficients.csv) 中的大整数建议用文本方式读取。`python coefficients.py` 用正反两种算法逐项核对这张表。`python regenerate.py` 把 JSON 重新编码并与 183 个生成的 Lean 模块比较。

## 完整形式化

在工程的 `lean` 目录运行。Lean 与 mathlib 的版本均为 4.35.0。

```text
lake exe cache get
lake build Erdos23.TowerTheorem
lake env lean AuditNine.lean
lake env lean AuditNumbers.lean
```

[AuditNine.lean](../lean/AuditNine.lean) 直接检查了 25 点图上的命题、明确的五边形例子及五个定理的公理依赖。公理只有 `propext`、`Classical.choice`、`Quot.sound`。主证明没有待证前提，也无需把 Python 输出当作公理。[AuditNumbers.lean](../lean/AuditNumbers.lean) 额外核对论文表中的数字。

希望限制并发时，缓存依赖后可在本目录改用 `python verify_lean.py --jobs 2 --fresh`。这会从源码重编主定理依赖的 210 个本地模块，再从空环境重放包括依赖库在内的证明。只想复编与检查公理，可省略 `--fresh`。

## 范围与来源

[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/23.lean)（固定提交 `91804c04`）已将这个特例列为已解决。这里的成果是独立九点整数证书和完整 Lean 形式化，没有主张最先解决。证明沿用我们此前 [20 点项目](https://certxiv.org/abs/certxiv:2612.00127v1)（及 [n≤3 项目](https://certxiv.org/abs/certxiv:2612.00112v5)）的原命题、割的初等引理及一般下界。上界不引用 20 点结论，也不需要旧的分度数枚举。
