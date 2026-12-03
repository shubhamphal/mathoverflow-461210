# Strict and Metric Flatness of the Banach Module L_infty(S, mu) over C_0(S) (MathOverflow 461210)

Lean 4 and Mathlib (`v4.35.0-rc2`) formalization and companion 29-page AMS paper resolving
[MathOverflow question 461210](https://mathoverflow.net/questions/461210) (posed by `Norbert` on
December 28, 2023), together with the open metric-flatness and topological-flatness classification
problems for `L_infty(S, mu)` over `C_0(S)` in Section 3.3 (Tables 1 and 2) of N. T. Nemesh
([arXiv:2203.09765v1](https://arxiv.org/abs/2203.09765v1), 2022).

## Mathematical Summary

Let `S` be an arbitrary (not necessarily metrizable or `sigma`-compact) locally compact Hausdorff
space with Alexandroff one-point compactification `S_infty = S U {infty}`, let `mu` be a finite
regular Borel measure on `S`, and regard `L_infty(S, mu)` as a left Banach module over `C_0(S)` by
pointwise multiplication. Define the local essential multiplicity `m_mu(s)` at `s in S` and the
essential multiplicity at infinity `m_mu(infty)` in `N U {infty}` as the suprema of `n in N` for
which there exist `n` pairwise disjoint Borel sets `E_1, ..., E_n` having positive `mu`-measure on
every open neighborhood of `s`, respectively outside every compact subset of `S`.

1. **Strict flatness characterization and automatic uniform boundedness**
   (`essentialMultiplicity_eq_gelfandFiber_encard`,
   `essentialMultiplicity_automatic_uniform_bound`, `mathoverflow_461210`,
   `linfty_strictlyFlat_iff`, `linfty_strictInjectivityConst_bounds`): `L_infty(S, mu)` is strictly
   flat over `C_0(S)` (equivalently strictly flat on general bounded right modules, or such that
   `L_infty(S, mu)*` is strictly injective) if and only if `m_mu(s) < infty` for every `s in S` and
   `m_mu(infty) < infty`. Pointwise finiteness of `m_mu` on `S_infty` upgrades automatically to a
   uniform finite bound `N` and coincides with finiteness of all Gelfand fibers `F_mu(p)` over
   `S_infty`. When `N >= 1` is the maximum multiplicity on `S_infty`, the dual strict injectivity
   constant obeys `sqrt(N / 2) < sqrt(N^2 / (2 * N - 1)) <= gamma_C(N) <= inj <= 3 * N`, sharpened
   to `inj <= N` for compact `supp(mu)` and `max(2, gamma_C(N)) <= inj <= 3 * N` for non-compact
   `supp(mu)`, where `gamma_C(n)` is the complex Steinhaus-Rutovitz constant
   (`rutovitzConst_values_and_bounds`, with `gamma_C(1) = 1` and `gamma_C(2) = 4 / pi`).
2. **Non-metrizable bounded-fiber theorem for `C(Omega)` and quantitative duality**
   (`exists_moduleProjectiveTensor_and_operator`, `strictlyFlat_iff_dual_strictlyInjective`,
   `metricallyFlat_iff_dual_metricallyInjective`, `continuousMap_strictlyFlat_iff_boundedFibers`,
   `continuousMap_pointwiseFinite_not_strictlyFlat`): for any continuous map `pi : Omega -> S_infty`
   from any compact Hausdorff space `Omega`, `C(Omega)` is strictly flat over `C_0(S)` if and only
   if `sup_{p in S_infty} |pi^{-1}({p})| < infty`, whereas pointwise finite fibers do not suffice
   even for compact metrizable `S` and `Omega`.
3. **Metric flatness characterization** (`linfty_metricallyFlat_iff`): for `mu != 0`,
   `L_infty(S, mu)` is metrically flat over `C_0(S)` if and only if `supp(mu)` is compact and
   `m_mu(s) <= 1` for every `s in S`, equivalently `supp(mu)` is compact and every class in
   `L_infty(S, mu)` admits a norm-preserving continuous representative in `C_0(S)`.
4. **Stone-Cech counterexamples and first-countable collapse**
   (`punctured_stoneCech_strictlyFlat_noncompact_support`,
   `compact_support_of_strictlyFlat_sigmaCompact`, `collapsed_stoneCech_strictlyFlat_not_cstarIso`,
   `strictlyFlat_iff_finite_support_of_firstCountable`, `classical_measures_not_strictlyFlat`): for
   every `r >= 1`, punctured Stone-Cech spaces `S_r = beta N \ {omega_1, ..., omega_r}` admit
   full-support regular Borel probability measures with non-compact support and strictly flat
   `L_infty(S_r, mu_r)` (`m_{mu_r}(infty) = r`), refuting Observation 1 of Question 461210, while
   `sigma`-compactness of `supp(mu)` restores compactness; for every `N >= 2`, collapsed Stone-Cech
   quotients `K_N` yield strictly flat compact examples not algebra-isomorphic to `C_0(K_N)`; and on
   first-countable spaces strict flatness, metric flatness, and finite support coincide.

## Repository Layout

- `Mathoverflow461210.lean` -- standalone universe-polymorphic formalization (8,532 lines, 17
  selective Mathlib imports, 29 public definitions, 17 exported theorems, and 150 private
  declarations in namespace `Mathoverflow461210`).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- self-contained theorem-statement
  specification, solution re-export, and `comparator` configuration for all 17 exported theorems.
- `paper/mathoverflow_461210.tex`, `paper/mathoverflow_461210.pdf` -- companion 29-page AMS paper
  with complete line-indexed tables covering all 29 public definitions and all 17 exported theorems.
- `formalization.yaml` -- `v0.4` formalization metadata and statement alignment table.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `docbuild/` -- Lake package and
  `doc-gen4` configuration pinned to `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2`.
- `scripts/`, `test/`, `.github/workflows/ci.yml` -- source hygiene checks, `formalization.yaml`
  validator and test suite, and continuous integration workflow.

## Exported Theorems

All 29 public definitions (`#L66`--`#L314`) and all 17 exported theorems live in namespace
`Mathoverflow461210`:

| Theorem | Line | Paper Result |
| :--- | ---: | :--- |
| `exists_moduleProjectiveTensor_and_operator` | `#L889` | Theorem 1.1(a): existence and functoriality of `X hat-otimes_A F` |
| `strictlyFlat_iff_dual_strictlyInjective` | `#L1676` | Theorem 1.1(b): quantitative strict flatness-injectivity duality |
| `metricallyFlat_iff_dual_metricallyInjective` | `#L1831` | Theorem 1.1(c): metric flatness-injectivity duality |
| `rutovitzConst_values_and_bounds` | `#L2577` | Theorem 1.1(d): values and Holder bounds for `gamma_C(n)` |
| `continuousMap_strictlyFlat_iff_boundedFibers` | `#L5145` | Theorem 1.2: non-metrizable bounded-fiber theorem for `C(Omega)` |
| `continuousMap_pointwiseFinite_not_strictlyFlat` | `#L5264` | Proposition 1.5: pointwise-finite-fiber `C(Omega)` counterexample |
| `essentialMultiplicity_eq_gelfandFiber_encard` | `#L6161` | Theorem 1.3(a): `m_mu(p) = \|F_mu(p)\|` and support criteria |
| `essentialMultiplicity_automatic_uniform_bound` | `#L6562` | Theorem 1.3(b): automatic uniform bound for `m_mu` on `S_infty` |
| `mathoverflow_461210` | `#L6873` | Theorem 1.4: main 7-way strict flatness characterization |
| `linfty_strictlyFlat_iff` | `#L6975` | Theorem 1.4: direct multiplicity iff for strict flatness |
| `linfty_strictInjectivityConst_bounds` | `#L6986` | Theorem 1.4: two-sided bounds on dual strict injectivity constant |
| `linfty_metricallyFlat_iff` | `#L7057` | Theorem 1.6: 4-way metric flatness characterization (`mu != 0`) |
| `punctured_stoneCech_strictlyFlat_noncompact_support` | `#L7496` | Theorem 1.7(a): punctured `beta N` non-compact-support examples |
| `compact_support_of_strictlyFlat_sigmaCompact` | `#L7659` | Theorem 1.7(b): compact support restored under `sigma`-compactness |
| `collapsed_stoneCech_strictlyFlat_not_cstarIso` | `#L7765` | Theorem 1.7(c): collapsed `beta N` examples with `C_0 !~= L_infty` |
| `strictlyFlat_iff_finite_support_of_firstCountable` | `#L8236` | Theorem 1.8(a): first-countable equivalence with finite support |
| `classical_measures_not_strictlyFlat` | `#L8409` | Theorem 1.8(b): non-flatness for `[0, 1]`, `OnePoint N`, and `N` |

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py Mathoverflow461210.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

Every exported theorem is proved without `sorry`, `decide`, `native_decide`, heartbeat overrides,
or custom axioms, and depends only on `[propext, Classical.choice, Quot.sound]`.

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache
License, Version 2.0 (`LICENSE`).
