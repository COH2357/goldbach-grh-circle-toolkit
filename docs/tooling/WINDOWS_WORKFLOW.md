# Windows Local Workflow Notes (`goldbach-proofs` + Lean 4.36.0)

在 Windows + PowerShell 环境下配合 `CGandGameEngineLearner/goldbach-proofs` 使用本工具包时踩过的工程坑与稳定解法：

## 1. `gh` / `goldbach.py` 在本地代理下的 HTTP/2 断流问题
如果系统设置了全局代理（如 `127.0.0.1:7890`），`gh` 与 `tools/goldbach.py` 调用 API 时可能出现 `EOF` / `HTTP/2 stream error`。在 PowerShell 中调用前显式清空代理并关闭 Go HTTP/2 client 可稳定解决：

```powershell
$env:GODEBUG = "http2client=0"
$env:HTTP_PROXY = ""
$env:HTTPS_PROXY = ""
$env:http_proxy = ""
$env:https_proxy = ""
python tools/goldbach.py status
```

## 2. 多工作区快速复用（避免每次从 GitHub 重新克隆与重新编译 `.lake`）
同时维护主干缓存仓与多个任务工作区时，直接本地克隆干净主干再重设 `origin` 比远端克隆快一个数量级，且不会触发远端断流：

```powershell
git clone D:\goldbach-work-clean D:\goldbach-work-new
git -C D:\goldbach-work-new remote set-url origin https://github.com/CGandGameEngineLearner/goldbach-proofs.git
```

保持一个只读主干 checkout 的 `.lake` 编译缓存不动，所有本地 `compile_fast.py` 与 `verify_full_mathlib.py` 都指向它的 `--repo`，无需在每个新工作区重编 Mathlib。

## 3. 提交前必须通过的两道本地检查
1. **严格 LF 行尾**：Windows 默认容易生成 CRLF，会被上游检查拒绝；`assemble_module.py` 和 `verify_full_mathlib.py` 均内置 CRLF 强校验。
2. **全量 `import Mathlib` 模拟**：使用轻量 `grh_stub` 编译通过后，务必跑一次 `verify_full_mathlib.py --inject-mathlib`；全量 Mathlib 下可能出现更重的类型类搜索，个别复杂定理需要 `set_option maxHeartbeats 800000 in`（注意 `outside-guard.mjs` 允许 `maxHeartbeats` 选项）。
3. **取模 `%` 与守卫规则**：上游 `outside-guard.mjs` 会拦截紧贴标识符的 `%`（如 `n%d`）以及注释中的敏感保留字（如独立的 `prefix` / `axiom` / `sorry` 等）。将 `n%d` 写为带空格的 `n % d` 与原命题在 Lean 内核中**定义相等（`rfl`）**，且能干净通过守卫。
