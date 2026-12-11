# FourierConvergence

[![Lean Action CI](https://github.com/id5463/fourier-convergence/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/id5463/fourier-convergence/actions/workflows/lean_action_ci.yml)

Formalization of classical 1D Fourier series convergence theorems on `AddCircle T` (`T > 0`) in Lean 4 / Mathlib:

- **Dirichlet's Pointwise Convergence Theorem** (Dini's criterion), via the Riemann–Lebesgue lemma and the Dirichlet kernel.
- **Fejér's Pointwise & Uniform Convergence Theorems**, via the Fejér kernel (Cesàro means of Fourier partial sums).

**Status:** All theorems proved with zero `sorry`, zero `admit`, and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Theorems

| Lean Name | File | Statement |
|---|---|---|
| `FourierConvergence.dirichletKernel_eq_sin_div_sin` | `FourierConvergence/DirichletKernel.lean` | Closed-form Dirichlet kernel $D_N(t) = \frac{\sin((2N+1)\pi t/T)}{\sin(\pi t/T)}$ |
| `FourierConvergence.fejerKernel_nonneg` | `FourierConvergence/FejerKernel.lean` | Non-negativity of the Fejér kernel $K_N(t) \ge 0$ |
| `FourierConvergence.fejerKernel_le_inv_sin_sq` | `FourierConvergence/FejerKernel.lean` | Tail bound $K_N(t) \le \frac{1}{N \sin^2(\pi t/T)}$ |
| `FourierConvergence.tendsto_intervalIntegral_sin_mul` | `FourierConvergence/DirichletTheorem.lean` | Riemann–Lebesgue lemma for $\int_a^b g(t)\sin(wt)\,dt \to 0$ |
| `FourierConvergence.dirichlet_tendsto_of_dini` | `FourierConvergence/DirichletTheorem.lean` | **Dirichlet's Theorem**: $L^1$ + Dini condition at $x \implies S_N f(x) \to f(x)$ |
| `FourierConvergence.fejer_tendsto_of_continuousAt` | `FourierConvergence/FejerTheorem.lean` | **Fejér's Pointwise Theorem**: $L^1$ + continuous at $x \implies \sigma_N f(x) \to f(x)$ |
| `FourierConvergence.fejer_tendstoUniformly` | `FourierConvergence/FejerTheorem.lean` | **Fejér's Uniform Theorem**: $f \in C(\mathbb{T}_T, \mathbb{C}) \implies \sigma_N f \to f$ uniformly |

## Build & Verification

Toolchain: Lean `v4.33.1`, Mathlib `v4.33.1` (pinned in `lake-manifest.json`).

```sh
lake exe cache get
lake build
bash verify.sh
```

`verify.sh` checks that no source file contains `sorry`, `admit`, or custom `axiom`, builds `FourierConvergence`, and verifies via `#print axioms` that all main theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.

## License

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
