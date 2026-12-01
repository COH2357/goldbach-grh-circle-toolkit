<!-- 感谢贡献！勾选并填空即可，不适用的项写「不适用」。详细规则见 CONTRIBUTING.md。 -->

## 变更内容

<!-- 一两句话说清做了什么、为什么。涉及 Lean 模块请写出模块名与主定理名。 -->

-

## 验证命令与结果

<!-- 贴命令 + 退出码 / 关键输出，不要只写「已通过」。 -->

- [ ] `python .github/scripts/main_guard.py` → 
- [ ] `python scripts/check_tool_catalog.py` → 
- [ ] `python -m unittest discover -s tests` → 
- [ ] 「若仓库中存在 `scripts/check_links.py`」`python scripts/check_links.py` → 

## 是否改动 Lean 模块

- [ ] 否（只改文档 / 脚本 / 测试）
- [ ] 是 → 模块：``
  - [ ] 已运行 `python verify.py --project <goldbach-proofs>/lean`，结果（公理审计 / 编译 / 退出码）：
  - [ ] 已按 CONTRIBUTING 第 4 节同步：`lean/Examples.lean`、`docs/tool_catalog.json`、`README.md` 计数、`verify.py`（`mods` + `AUDIT_DECLS`）、`scripts/to_delivery_fragment.py` 的 `TOOLKIT_MODULES`、`ATTRIBUTION.md`

## 模型与工具声明

<!-- 用了 AI 生成或大幅辅助就必须填；写清人工复核到哪一步。 -->

- 生成模型 / 版本：
- Harness / 版本：
- 人工复核范围：

## 合规

- [ ] 无 secret / token / 私钥 / `.olean`、`.lake` 等构建产物
- [ ] 新增或修改的文件是 **LF** 换行（无 `CRLF`）
- [ ] 若吸收了他人工作，已在 `ATTRIBUTION.md` 写明原作者、来源 PR/讨论与许可
- [ ] 未把开放任务的证明或题面剧透带进本仓

## 关联 issue

<!-- 用 Closes #N 关联；社区工具候选请先走 Issue 模板登记。 -->

Closes #
