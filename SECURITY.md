# Security & Main Branch Governance Policy

## Main Branch Protection

The `main` branch of `goldbach-grh-circle-toolkit` is protected against unauthorized, accidental, or unverified modifications (from both human contributors and automated AI agents):

1. **No Direct Pushes / Force-Pushes / Deletions**: All changes must enter via Pull Request. Force-pushing and deleting `main` are blocked for everyone (including administrators and tokens used by local AI agents) via Repository Ruleset `main-immutable-and-ci-gate`.
2. **Tiered Review Governance (`CODEOWNERS`)**:
   - **Content layer** (`lean/`, `docs/`, `research_handoff/`, general scripts/tests): requires passing CI (`main-guard`) and approval from a core maintainer (`@ClaydenPyridine`, `@JasperHuwww`, `@233zhang711`, `@YiMing-N8S`) or `@Crescent12138`.
   - **Security, CI & verification gate layer** (`.github/`, `verify.py`, `scripts/check_*.py`, `AGENTS.md`, `SECURITY.md`): restricted to `@Crescent12138` to prevent self-modifying guards.
   - Stale approvals are automatically dismissed on new pushes, and the author of the last push cannot self-approve (`require_last_push_approval`).
3. **Automated Static Guard (`main-guard`)**: Every PR is checked for:
   - Strict LF line endings on `.lean`, `.py`, `.sh`, `.yml`, `.yaml` files
   - **Verified Core (`lean/GoldbachCircleToolkit/`, `lean/TwistedPrimeSumGRH/`, `lean/Examples.lean`)**: zero `sorry` / `admit` / `axiom` (with or without modifiers) / `unsafe` / `implemented_by` / `extern` / `native_decide` / `sorryAx` / `ofReduceBool` / `trustCompiler`, and zero compile-time meta-execution / IO primitives (`run_cmd`, `#eval`, `initialize`, `builtin_initialize`, `IO.Process`, `IO.FS`, `IO.getEnv`), using a stack-based Lean 4 lexer covering nested comments, char/raw/nested-interpolated strings, and guillemet identifiers (preserving identifier characters inside `«...»`)
   - **Research Sandbox (`research_handoff/**/*.lean`, `docs/attempts/**/*.lean`)**: blocks compile-time meta-execution / IO primitives (`run_cmd`, `#eval`, `initialize`, `builtin_initialize`, `IO.Process`, `IO.FS`, `IO.getEnv`) and `unsafe` / `extern` / `implemented_by` / `sorryAx` / `ofReduceBool` / `trustCompiler`
   - Valid Python syntax and valid JSON formatting
   - Absence of leaked secrets (including GitHub tokens, modern `sk-proj-` / `sk-ant-` API keys, private keys), compiled binaries (`.olean`, `.exe`, etc.), and insecure GitHub Actions workflows (`pull_request_target`, `workflow_run`, write `permissions:`, unpinned actions or `docker://` images)
4. **GitHub Actions Hardening**: Workflows run with least-privilege `contents: read` permissions and 40-char SHA-pinned actions.

## Guidance for AI Agents & Collaborators

See [`AGENTS.md`](./AGENTS.md) for the full autonomous-agent contract:

- Never push directly to `main`; always work on a feature branch or fork and open a Pull Request.
- Never commit tokens, `.env` files, credential caches, or `.olean` / `.lake` build artifacts.
- Keep Tier-1 verified Lean modules under `lean/` free of `sorry` and custom axioms. Experimental or partial proof handoffs belong in `docs/attempts/` or `research_handoff/`.

## Reporting a Security or Integrity Issue

If you discover a leaked credential, a soundness/axiom bypass in a verified Lean module, or a guard/workflow vulnerability, **do not publish a working bypass PoC in a public Issue**. Please contact `@Crescent12138` directly via GitHub or open a GitHub Private Security Advisory.
