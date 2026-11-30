# Classifying multiply connected wandering domains

A Lean formalisation of **“Classifying multiply connected wandering domains”** by **Gustavo Rodrigues Ferreira and Lasse Rempe**. The source is an updated version of [arXiv:2405.12165v2](https://arxiv.org/abs/2405.12165v2), preserved in this repository as [the supplied manuscript PDF](source/MCWD.pdf).

The paper classifies the internal dynamics of wandering Fatou components of meromorphic functions through hyperbolic distances, derivative norms and injectivity radii. It distinguishes essentially thick and essentially thin behaviour, constructs harmonic contracting and eventually isometric singular foliations in the thin case, and relates the classification to eventual connectivity. It also constructs a meromorphic wandering domain that is locally eventually isometric but not globally eventually isometric. Supporting results treat non-autonomous systems of holomorphic maps between hyperbolic Riemann surfaces, harmonic functions, ends and harmonic measure.

This project contains an explicit formalised result for every numbered statement in the paper. Proof routes in the paper have been followed for the formalisation, except in a few cases where another route was more efficient for the formalisation (e.g., giving a direct argument rather than separately formalising a cited result). See [Notes on proof routes](docs/PROOF_ROUTES.md).

## Coverage and reading the statements

[Challenge.lean](Challenge.lean) is the Palomar statement file. It contains all numbered statements from the introduction of the paper: Propositions 1.1 and 1.4, Theorems 1.5, 1.6, 1.8 and 1.9, and the quoted Theorem A from the introduction. Every non-Mathlib definition needed for these statements is displayed directly, with short hover documentation. It imports Mathlib only.

Lasse Rempe, an author of the source paper and the formalisation’s maintainer, reviewed the formal introduction statements through several revisions to align their mathematical meaning and improve readability. The current revision implements the reviewed manuscript definitions and has passed the renewed local declaration/axiom checks and independent statement-reading reviews. Fidelity of the other section files to the declarations in the paper was checked in independent AI reading reviews.

The numbered statements from the paper are present in separate files, in paper order:

| Section | Statement file | Contents |
|---|---|---|
| 1 — Introduction | [Challenge.lean](Challenge.lean) | Distortion, radii, classification, example, foliations and quoted Theorem A. |
| 2 — Preliminaries | [Section02.lean](StatementSections/Section02.lean) | Realisation, Schwarz–Pick, coverings and geometric limits. |
| 3 — Infinitesimal behaviour | [Section03.lean](StatementSections/Section03.lean) | Distortion, injectivity radii and thickness. |
| 4 — Global behaviour | [Section04.lean](StatementSections/Section04.lean) | Limit maps, deck groups, foliations, annuli and grand orbits. |
| 5 — Harmonic functions and ends | [Section05.lean](StatementSections/Section05.lean) | Harmonic coordinates, logarithmic limits and harmonic measure. |
| 6 — Eventual connectivity | [Section06.lean](StatementSections/Section06.lean) | Non-autonomous classification and meromorphic connectivity. |
| 7 — Examples | [Section07.lean](StatementSections/Section07.lean) | The model construction underlying the meromorphic example. |
| Additional results | [External.lean](StatementSections/External.lean) | Planar Riemann–Hurwitz and the required nonproper Bolsch connectivity consequence. |

All 37 result interfaces are retained across these files. The seven introduction proofs are in [Solution.lean](Solution.lean); the other thirty proved interfaces are in [SectionSolutions.lean](packages/Interface/Readable/MCWDClassification/Readable/SectionSolutions.lean), using the subject libraries. Companion files contain intentional statement-only placeholders, are outside the selected introduction Comparator configuration, and are not imported by the proof library. The external statements do not claim an arbitrary-genus Riemann–Hurwitz theorem or all of Bolsch’s paper.

The supplied final manuscript and the formal statements use the same common starting time for distance constancy in the definition of an eventually isometric foliation. See the [statement alignment notes](docs/STATEMENT_NOTES.md) for the mathematical conventions.

See [the reading guide](docs/CHALLENGE_GUIDE.md) for the definitions and interfaces. See [the statement alignment notes](docs/STATEMENT_NOTES.md) for documented conventions and the alignment of the formal statements with the supplied PDF. Plane maps on sub-domains use globally defined ordinary functions ℂ → ℂ, in line with Mathlib conventions. 

Palomar permits exactly one Comparator configuration per submission and entry. Several configurations in one repository would require separate submissions and produce separate entries. The present arrangement keeps one introduction statement file for the intended entry and retains the complete paper's statements for readers.

## Repository layout

Only `Challenge.lean` and `Solution.lean` are Lean files at the repository root. Supporting modules are grouped by subject under `packages/`, with attributed reused libraries in their own source roots. [The module layout](docs/MODULE_LAYOUT.md) describes those groups.

- `StatementSections/` contains the later statement files linked above.
- `DefinitionSections/` contains the mathematical data used by those companion files; it is not imported by the main Challenge.
- `source/` contains the exact supplied PDF and its provenance record.
- `docs/` contains the reading guide, coverage, status and verification records.
- `formalization.yaml` records mathematical scope, sources, human authorship, AI assistance and reused formalisation projects.
- `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` pin the build environment.
- `comparator.json` selects the public Challenge/Solution declarations.
- `portable-lock.json` records source hashes and dependency provenance.

Private manuscript versions, editorial reports, author queries and development audit archives are retained separately in the working project.

## Building

Use the pinned Lean toolchain and open this repository folder as the Lean project in Visual Studio Code. After obtaining the Mathlib cache, build the statement, proof and companion targets:

```text
lake exe cache get
lake build Challenge
lake build Solution
lake build MCWDClassification.Readable.SectionSolutions
lake build StatementSections
```

The statement target is intended to be usable without building the full mathematical proof library. The ignored `.lake/` directory is a local build cache and is not part of the submission payload.

## Verification status

The current source passed the introduction and section-proof builds, all
37 statement-type comparisons, 65 definition-body checks, 108 axiom reports
and the general path-length comparison. Only the standard Lean axioms
propext, Classical.choice and Quot.sound occurred.

Actual Comparator accepted the seven introduction theorem targets and
45 definition targets with Lean and NanoDa; the independent con-ron replay
also accepted the solution export. The human-facing interface and new proof
files passed Mathlib's standard linters, apart from deliberate statement holes.
See [verification details](docs/VERIFICATION_LOCAL.md).

These local checks do not certify the registry's full fresh-build workflow
or its execution-time limit. Palomar performs that verification at submission.


## Authorship, sources and licensing

**[Lasse Rempe](https://orcid.org/0000-0001-8032-8580)** is the author and responsible maintainer of this formalisation. **Ferreira and Rempe** are the authors of the mathematical source paper. OpenAI Codex assisted with Lean auto-formalisation and a purely editorial review, and prepared plotting/LaTeX code for both author-prescribed figures. The authors specified their mathematical models and reviewed the figures. Claude Opus 5.5 (Anthropic) provided independent statement-reading reviews of the 13, 16, 19 and 21 November 2026 packets, comparing the Lean statements, definitions and packet documentation with the manuscript and, on 19 November, Bolsch’s paper. On 30 November 2026 Claude also reviewed the complete candidate source, scanning all shipped modules for admissions and axioms, spot-checking proof routes, and checking metadata and attribution. Claude did not compile, run or kernel-check Lean code and did not review all proofs. The recorded Codex models are GPT-6.1 Sol, GPT-6 Astra and GPT-6.2 Astra; their distinct roles and Claude’s reading-review contribution are recorded in `formalization.yaml`. The authors retained responsibility for mathematical revisions.

The development reuses Mathlib, Tau Ceti, RiemannDynamics, BoundedWanderingDomains, WanderingDynamics, FunctionTheory and other attributed projects. Mathematical sources include Bolsch’s connectivity theorem and the other ingredients listed in the metadata.

The project’s own code is released under **[Apache-2.0](LICENSE)**. Reused code retains its original licence and attribution: see [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) and [the provenance index](THIRD_PARTY.md). The scholarly manuscript is separately copyrighted; the code licence does not relicense the PDF.
