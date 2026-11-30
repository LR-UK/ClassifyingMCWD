# Local verification

The current source passed Lean compilation for the seven introduction proofs,
the separate thirty section-result proofs, and all statement companions.
Independent elaboration checked all 37 result types against their proved
counterparts, 65 definition bodies, 108 axiom reports and the general
displayed/native path-length equality. Reported axioms were restricted to
propext, Classical.choice and Quot.sound.

Actual Comparator checked the seven selected introduction theorems and
45 definition targets. Lean and NanoDa accepted the isolated declaration
exports; the independent con-ron replay also accepted the solution export.
Positive and negative controls preceded comparison. The check used the pinned,
unmodified Palomar verifier helpers at commit
14aa8d6b3c2f14a8540605e37144560b9a00e7e7.

The seven human-facing interface and new proof files were also elaborated
with Mathlib's standard linter set enabled. These checks produced only the
seven deliberate Challenge placeholders. Statement companions retain their
thirty deliberate placeholders and do not enter the proof dependency closure.
Every module affected by the interface changes was covered by the rebuild.

These are local checks using an incremental build followed by isolated exports
and independent judging. They are not a certificate for the registry's complete
fresh-build workflow or its 19,800-second execution budget. Palomar applies
its own fresh verification when the fixed repository commit is submitted.

Exact scope, source fingerprint and result hashes are recorded in
[the machine-readable verification record](VERIFICATION_LOCAL.json).
The statement-only companion headers were reconciled to name the separate
proved-section module; their noncomment source and proof dependencies were unchanged.
The source inventory and retained licence mappings are in portable-lock.json.
The source paper is the single final, uncoloured source/MCWD.pdf.
