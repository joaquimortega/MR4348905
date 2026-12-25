# Blueprint of MR4348905
J. Antezana, J. Marzo, J. Ortega-Cerdà, *Necessary conditions for interpolation by multivariate polynomials*, Comput. Methods Funct. Theory **21** (2021), 831–849.

Statement-level definitions: `PolyInterp/Defs.lean` (imports only Mathlib). Theorems in the form of the paper: `PolyInterp/Main.lean`. Each document explains the statements and the proofs of its files.

| Document | Files | Results of the paper | Uses |
|---|---|---|---|
| `A_hilbert.md` | `Hilbert/{Kernel,Transport,PolySpace,Density}` | Definitions 1, 2, moment problem, proof of Theorem 1 (transport), Theorem C | – |
| `B_zonal.md` | `Zonal/{Basic,Localized,MehlerHeine}` | one-variable part of Theorem A and of the Kroó–Lubinsky limit | – |
| `C_ball.md` | `Ball/{Average,Distance,Kernel,Volume,Carleson}` | Proposition 4, Theorem A, Lemma B, (3.8), Theorem 7, separation for μ_a | A, B, D |
| `D_localized.md` | `Localized/Basic` | common part of Lemma B and Theorem 6 | A |
| `E_domain.md` | `Domain/{Geometry,Metric,Kernel,Carleson}` | Section 2.2, Theorems 3, 5, 6 | C, D |
| `F_riemannian.md` | `Domain/Riemannian` | the metric of Section 2.2 | E (Geometry) |
| `G_density.md` | `Density/{Convex,Ball}`, `Ball/Asymptotics` | Theorems 1, 8, Remark after Theorem 8 | A, B, C, E, `Pluripotential/BLUEPRINT.md` |
| `H_orthogonal.md` | `Ball/Universality`, `Fuglede/{Bessel,Orthogonal}`, `Orthogonal/{Sampling,Basis}` | Propositions 9, 10, Theorems D, 2 | B, C, G |
| `Pluripotential/BLUEPRINT.md` | `Pluripotential/*`, `Equilibrium/Convergence` | convergence to the equilibrium measure (Section 2.1) | A, E |
| `Pluripotential/BLUEPRINT_C.md` | `Pluripotential/{Localization,Existence}`, `Equilibrium/Existence` | existence and uniqueness of the equilibrium measure | `Pluripotential/BLUEPRINT.md`, G |
| `I_examples.md` | `Examples/{Line,Sparse}` | example of Section 3.4; counterexample to the Remark | C, G |

**Results of the literature.** Proved here: Theorem A and Lemma B (Petrushev–Xu), (3.8) (Dai–Xu), Theorem C (Berman–Ortega-Cerdà), Theorem D (Fuglede), the limit of Kroó and Lubinsky, the asymptotics of the Bergman measures of the ball, and the theorem of Berman, Boucksom and Witt Nyström for the convex domains (`BermanBoucksomWittNystrom Ω`), used in `theorem1`, `theoremC` and `eq_ballEquilibrium` (the equilibrium measure of the ball is `ballEquilibrium n`; Theorem 8 is stated for this explicit measure). The last one was a hypothesis when the other documents of this folder were written; its proof document is `Pluripotential/BLUEPRINT.md`.

**Not formalized.** The claim, without proof in the paper, that there are interpolating and sampling sequences with density arbitrarily close to the critical one (Remark after Theorem 8), and the remark on spherical designs.

**Conventions.** Constants do not depend on the degree `k≥1`. `#(Λ_k∩A)/dim P_k` is in `ℝ≥0∞`, so `limsup` and `liminf` have no junk values. An anisotropic distance on `Ω` is any `ρ` comparable to `modelDist Ω`; the metric of the paper is one (document F).
