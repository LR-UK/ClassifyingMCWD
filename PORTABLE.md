# MCWD Classification — Palomar review candidate

[Challenge.lean](Challenge.lean) states the numbered paper results by section,
followed by the major external statements formalised here.
[Solution.lean](Solution.lean) supplies their proofs.
The source is [the supplied manuscript PDF](source/MCWD.pdf).

The introduction displays every non-Mathlib definition it uses, and was
checked separately with selected Mathlib only. Later sections use the data
modules in DefinitionSections/. The complete Challenge imports nine of these
modules and four selected Tau Ceti modules, with no proof-library imports.

Use the pinned toolchain. To read or check the Challenge:

    python scripts/portable-fetch-cache.py
    lake build Challenge

Build the proofs separately:

    lake build Solution

Only Challenge.lean and Solution.lean are top-level Lean files.
Subject libraries live under packages/. See [the interface guide](docs/CHALLENGE_GUIDE.md)
and [the source layout](docs/MODULE_LAYOUT.md).
The ignored .lake directory is a local cache, outside the submission payload.

Local checks passed for 37 public theorem types, 55 definition bodies, three
structure shapes and 95 public axiom roots. Only standard axioms occur.
The new interface proofs use the previously verified proof library; a new
all-source build and protected Palomar verification are not claimed.
See [the verification record](docs/VERIFICATION_2026-11-12.json).

Protected verification remains deferred. Licensing and registry metadata need
release review. Nothing has been published or submitted.
Private reviews and received LaTeX remain in the sibling MCWD-Classification
working folder. Third-party credits and licences are preserved.
