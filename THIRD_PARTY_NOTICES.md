# Third-party licences and attribution

The project’s own code is released under Apache-2.0; see [LICENSE](LICENSE). Reused code retains its original authorship and licence. The manuscript PDF is a separate scholarly source; the code licence does not relicense it.

This file collects the retained notices at the repository root. The original notice and licence files in third_party/ are also preserved verbatim. File-level source headers and portable-lock.json identify the included sources; upstream directory links inside historical notices describe the upstream distribution and may not exist in this rearranged source tree.

## Included records

- [19ba03a191c82882-THIRD_PARTY_NOTICES.md](third_party/19ba03a191c82882-THIRD_PARTY_NOTICES.md)
- [38eeb73c1ad33f3b-BlaschkeDiscMap.NOTICE.txt](third_party/38eeb73c1ad33f3b-BlaschkeDiscMap.NOTICE.txt)
- [44d4b40bd7b09076-RIEMANN_DYNAMICS_LICENSE](third_party/44d4b40bd7b09076-RIEMANN_DYNAMICS_LICENSE)
- [56b15026c278215f-THIRD_PARTY_NOTICES.md](third_party/56b15026c278215f-THIRD_PARTY_NOTICES.md)
- [b40930bbcf80744c-LICENSE](third_party/b40930bbcf80744c-LICENSE)
- [c169d69335e73190-THIRD_PARTY_NOTICES.md](third_party/c169d69335e73190-THIRD_PARTY_NOTICES.md)
- [c66e5ee1c48d2c30-THIRD_PARTY_NOTICES.md](third_party/c66e5ee1c48d2c30-THIRD_PARTY_NOTICES.md)
- [d8c4abc948663fa5-RMT4_LICENSE](third_party/d8c4abc948663fa5-RMT4_LICENSE)
- [ff3b210438cbaccb-THIRD_PARTY_NOTICES.md](third_party/ff3b210438cbaccb-THIRD_PARTY_NOTICES.md)

## Retained notices and licence texts

### 19ba03a191c82882-THIRD_PARTY_NOTICES.md

# Attribution

The domain-restricted definition of normal sequences, its restriction lemma,
and the one-point-compactification presentation of the Riemann sphere are
adapted from `ExpChaotic/Normality.lean` and `ExpChaotic/Spherical.lean` in
https://github.com/LR-UK/exp-chaotic (retrieved 16 September 2026).

Copyright (c) 2026 Lasse Rempe. Released under the Apache License, Version 2.0;
see LICENSE. The upstream project records generative-AI assistance and the
historical influence of John Harrison's HOL Light exponential-map formalisation.
No exponential-specific proof is required by this foundational library.

### 38eeb73c1ad33f3b-BlaschkeDiscMap.NOTICE.txt

Compatibility adaptation of FunctionTheory.Conformal.BlaschkeDiscMap.
Original exact source SHA256: e387417b21bfead00f4cf8f77c2e44977547e89498f1c38b9b2b04fc1b86fd91
Original source and its module licence mapping are preserved in the portable lock/failure archive.
Only the proof of blaschkeFactor_eq_unitDiscMoebius changes: it uses Tau Ceti coe_unitDiscMoebius.
All theorem statements, definitions, imports and line counts are unchanged. No sibling project was edited.

### 44d4b40bd7b09076-RIEMANN_DYNAMICS_LICENSE

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for describing the origin of the Work and
      reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may accept and charge a
      fee for, the acceptance of support, warranty, indemnity, or
      other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
   implied. See the License for the specific language governing
   permissions and limitations under the License.

### 56b15026c278215f-THIRD_PARTY_NOTICES.md

# Third-party notices

Mathlib is used at its pinned revision under Apache 2.0. Selected Tau Ceti
modules are included under their original names, copyright notices and Apache
2.0 licence. See [the source manifest and explanation](third_party/TauCeti/README.md)
and [the licence](third_party/TauCeti/LICENSE).

These public proofs are attributed to their upstream contributors. They are
checked from source, not introduced as trusted mathematical assumptions.

Selected sphere and normal-family modules from Li and Luo's Sullivan
project are retained under their original `NoWanderingDomains` names and
Apache 2.0 notices. See the [source manifest](third_party/NoWanderingDomains/README.md)
and [licence](third_party/NoWanderingDomains/LICENSE). These include Zalcman's
rescaling lemma and its spherical-derivative foundations.

### b40930bbcf80744c-LICENSE

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

### c169d69335e73190-THIRD_PARTY_NOTICES.md

# Source attribution

The mathematical source is *Eremenko's conjecture, wandering Lakes of Wada,
and maverick points*, David Martí-Pete, Lasse Rempe, and James Waterman,
[DOI 10.1090/jams/1049](https://doi.org/10.1090/jams/1049). The supplied paper
is not redistributed in this source package.

The sibling ComplexDynamics library adapts the normality and spherical
foundations of [LR-UK/exp-chaotic](https://github.com/LR-UK/exp-chaotic).
Its attribution and Apache 2.0 licence are retained in that project.

`vendor/schoenflies` contains the selected dependency closure of
[Álvaro Begué's Schoenflies project](https://github.com/alonamaloh/schoenflies-lean),
at revision `05a43d29cde026618777db3d4e4316204ccca237`, with the upstream
Apache 2.0 licence. `vendor/schoenflies/PROVENANCE.md` records the compatibility
edits and validation. Its source notices have been preserved.

`TruncatedSineCurve.lean` imports the pinned Mathlib
`Counterexamples.TopologistsSineCurve`, by Daniele Bolla and David Loeffler.
Mathlib's source and licence remain in its separately fetched dependency.
Our compact truncation, shrinking-chain construction, and dynamical use are
in the project modules.

The EPFL/LARA Jordan development was separately ported and checked during
source research, but is not a dependency of this package. It is recorded in
`docs/TOPOLOGY_SOURCES.md`.

### c66e5ee1c48d2c30-THIRD_PARTY_NOTICES.md

# Licensing and third-party attribution

The original project development is distributed under the Apache License,
Version 2.0; the complete text is in [LICENSE](LICENSE). Reused source retains
its own authorship, copyright notices and licence. Paper co-authorship and
AI assistance do not confer authorship of the reused proofs.

This inventory covers the **distributed source archive**, including source
files in dependency snapshots that are not imported by the two main theorems.
The snapshots' own notices and provenance records remain part of the package.

## Included licences and source records

| Component | Attribution | Included licence | Source and adaptation record |
| --- | --- | --- | --- |
| Riemann mapping and unit-disc shift adaptations | Yury Kudryashov, copyright 2026 and 2025 respectively | [Apache 2.0](LICENSE) | Details below; original notices in both files |
| FunctionTheory | Project development under Lasse Rempe's direction; third-party authors credited separately | [Licence](dependencies/FunctionTheory/LICENSE) | [Provenance](dependencies/FunctionTheory/PROVENANCE.md), [notices](dependencies/FunctionTheory/THIRD_PARTY_NOTICES.md) |
| ComplexDynamics | Lasse Rempe; normality foundations adapted from LR-UK/exp-chaotic | [Licence](dependencies/ComplexDynamics/LICENSE) | [Provenance](dependencies/ComplexDynamics/PROVENANCE.md), [notices](dependencies/ComplexDynamics/THIRD_PARTY_NOTICES.md) |
| ComplexApproximation | Project development under Lasse Rempe's direction | [Licence](dependencies/ComplexApproximation/LICENSE) | [Provenance](dependencies/ComplexApproximation/PROVENANCE.md), [notices](dependencies/ComplexApproximation/THIRD_PARTY_NOTICES.md) |
| EremenkosConjecture | Project development under Lasse Rempe's direction; mathematical paper authors credited below | [Licence](dependencies/EremenkosConjecture/LICENSE) | [Provenance](dependencies/EremenkosConjecture/PROVENANCE.md), [notices](dependencies/EremenkosConjecture/THIRD_PARTY_NOTICES.md) |
| Selected Tau Ceti modules | The Tau Ceti contributors; Chris Birkbeck where named in source headers; D. Cureton adaptation noted below | [Licence](dependencies/FunctionTheory/third_party/TauCeti/LICENSE) | [README](dependencies/FunctionTheory/third_party/TauCeti/README.md), [manifest](dependencies/FunctionTheory/third_party/TauCeti/UPSTREAM.json), [compatibility changes](dependencies/FunctionTheory/third_party/TauCeti/COMPATIBILITY.md) |
| Ray sphere-atlas adaptations and review copies | Geoffrey Irving | [Licence](dependencies/FunctionTheory/third_party/Ray/LICENSE) | [README](dependencies/FunctionTheory/third_party/Ray/README.md), [manifest](dependencies/FunctionTheory/third_party/Ray/UPSTREAM.json) |
| Selected NoWanderingDomains modules and finite-chart adaptation | Will (Ziang) Li; associated paper by Ziang Li and Yusheng Luo | [Licence](dependencies/FunctionTheory/third_party/NoWanderingDomains/LICENSE) | [README](dependencies/FunctionTheory/third_party/NoWanderingDomains/README.md), [manifest](dependencies/FunctionTheory/third_party/NoWanderingDomains/SOURCE.json) |
| Vendored Schoenflies modules | Álvaro Begué, copyright 2026 | [Licence](dependencies/EremenkosConjecture/vendor/schoenflies/LICENSE) | [Provenance](dependencies/EremenkosConjecture/vendor/schoenflies/PROVENANCE.md), [alignment](dependencies/EremenkosConjecture/vendor/schoenflies/ALIGNMENT.json) |

Each linked licence is the retained Apache 2.0 text for that component.
The individual source headers remain authoritative for file-level authorship.

## Yury Kudryashov: Riemann mapping and unit-disc shifts

`BoundedWanderingDomains/RiemannMappingFull.lean` and
`BoundedWanderingDomains/UnitDiscShift.lean` adapt, respectively:

- `Mathlib/Analysis/Complex/RiemannMapping.lean`;
- `Mathlib/Analysis/Complex/UnitDisc/Shift.lean`.

Source: [mathlib PR 33505](https://github.com/leanprover-community/mathlib4/pull/33505),
[urkud/mathlib4](https://github.com/urkud/mathlib4), commit
`d43061d911b1aeae0788591da437a3b115098962`.
Original copyright and author headers are retained. The adaptations narrow
imports, replace experimental prerequisites, and update proofs/API names for
Lean and Mathlib 4.34.0. The submission layout subsequently changed the local
module paths and imports. These are adapted public proofs, not independently
created proofs of Riemann mapping. They do not establish general plane-domain
uniformisation.

## Tau Ceti and its retained secondary attribution

The 138 selected modules are from
[TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti), commit
`f441315d5d3c9ccc377a691d7a7da00613010718`. The supplied alignment record
identifies 137 copies identical after line-ending normalisation and one
measure-theory compatibility port, `MeasureTheory/Function/Lp/LIntegralRpow.lean`.
The changes are documented in the linked compatibility record. Original
copyright and author headers are retained in all 138 files.

`TauCeti/Analysis/Complex/Conformal/Inverse/BoundaryCluster.lean` additionally
attributes its inverse-boundary-cluster development to **D. Cureton**,
[sphere-six-complex](https://github.com/deancureton/sphere-six-complex),
`SphereSixComplex/Periods/Uniformization/InverseBoundaryCluster.lean`, revision
`895c0a0`, under Apache 2.0. Its retained source note says that cusp-chart
material was omitted. This is a secondary attribution through Tau Ceti, not
an assertion that a separate copy of the entire sphere-six-complex project
is included. Source comments crediting other mathematical and formalisation
background, including Chris Birkbeck's AINTLIB work, are retained as well.

## Geoffrey Irving: Ray

The sphere-atlas source is
[Ray/Manifold/RiemannSphere.lean](https://github.com/girving/ray/blob/753f7131cf96f4651294de4398368abf136c34de/Ray/Manifold/RiemannSphere.lean),
commit `753f7131cf96f4651294de4398368abf136c34de`.
`FunctionTheory/RiemannSphere/Basic.lean` adapts its initial atlas and manifold
construction; `Coordinates.lean` adapts its finite-chart and inversion proofs.
The model abbreviation comes from `Ray/Manifold/Defs.lean`. Original review
copies, licence, retained definitions, omitted material and compatibility
changes are recorded under `third_party/Ray/`. The later sphere-domain
Riemann-mapping application is additional project work, not a result attributed
to Ray.

## Will (Ziang) Li and the Li–Luo Sullivan project

The eight selected `NoWanderingDomains` modules come from
[will1491/no-wandering-domains](https://github.com/will1491/no-wandering-domains),
commit `0a6497b0cc9ed39a6a705bf013449635894b56d0`.
Their source author and copyright holder is **Will (Ziang) Li**; the associated
paper is by **Ziang Li and Yusheng Luo**. The retained material includes sphere,
normal-family and Zalcman foundations. Per-file adaptation notes and the
manifest record explicit-import changes for the pinned Mathlib.

`FunctionTheory/NormalFamilies/FiniteChartConvergence.lean` extracts and
generalises a finite-chart convergence argument from Li's sphere-valued
Weierstrass proof. Its original copyright, author and adaptation notices are
retained. Neither these public proofs nor Zalcman's theorem are attributed
to the present paper's authors or its AI assistance.

## Álvaro Begué: Schoenflies

The 128-module selected closure of `Schoenflies.JordanSchoenflies` comes from
[alonamaloh/schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean),
commit `05a43d29cde026618777db3d4e4316204ccca237`.
All original source copyright and author headers are retained, together with
the complete licence. The initial import records identified 125
unchanged files after line-ending normalisation and compatibility edits to
`Subarc.lean`, `Endgame.lean` and `InitialPair.lean`. The supplied port updates
proof details for Lean 4.34.0 while retaining theorem statements.
The subsequent linter/deprecation update is documented in
[DEPENDENCY_COMPATIBILITY.md](DEPENDENCY_COMPATIBILITY.md); the current alignment
record retains the upstream hashes and records 63 identical files.

The application to simple connectivity of trapped components is additional
project work. The Schoenflies theorem itself remains attributed to Begué.

## ComplexDynamics and historical sources

The domain-restricted normal-sequence definition, its restriction lemma and
the sphere's one-point-compactification presentation adapt
`ExpChaotic/Normality.lean` and `ExpChaotic/Spherical.lean` from
[LR-UK/exp-chaotic](https://github.com/LR-UK/exp-chaotic), retrieved 16 September
2026, as recorded in ComplexDynamics. No commit is invented where the supplied
record gives only a retrieval date. The short definitions reproduced in
`Challenge.lean` have this same provenance.

The exp-chaotic source records generative-AI assistance and the historical
influence of John Harrison's HOL Light exponential-map formalisation. That
history is retained; no HOL Light implementation is bundled here.

## Separately fetched foundations

Mathlib and its Lake dependencies are pinned in `lake-manifest.json` and are
fetched separately. The `.lake` sources, caches and binaries are excluded from
this archive. Mathlib is an Apache 2.0 dependency at revision
`065356127b1dc0016f66b7283ce0ce2c4055aa55`; its contributors retain their source
notices. The manifest also records plausible, LeanSearchClient, importGraph,
ProofWidgets4, aesop, Qq, batteries and Cli. Their own licences accompany the
separately fetched packages. Lean itself is the separately installed toolchain.

## Mathematical sources and project credit

The paper's co-authors are **Nikolai Prochorov, Lasse Rempe and James Waterman**.
The working proof's mathematical and AI-assistance attribution is recorded in
`formalization.yaml`, separately from ownership of reused source.
Mathematical references include Zihao Ye's new no-wandering-domain proof,
Helena Mihaljević-Brandt and Lasse Rempe-Gillen's hyperbolic-density comparison,
and David Minda's *Quotients of hyperbolic metrics*; full references are in the
metadata. EremenkosConjecture additionally credits David Martí-Pete, Lasse Rempe
and James Waterman's *Eremenko's conjecture, wandering Lakes of Wada, and maverick
points*, DOI `10.1090/jams/1049`. These papers are references, not redistributed
texts. No endorsement by third-party authors is asserted.

The EPFL/LARA Jordan development was inspected in the supplied projects'
source research but is not a bundled dependency of this submission.

## Archive checks

`scripts/audit_attribution.py` checks that the recorded licence, notice and
provenance files exist and that the selected vendored files retain their
copyright and licence headers. Its report is `verification/attribution.json`.
Packaging also verifies that each recorded attribution file is present in the
ZIP with the same contents. These are source-package checks, not a claim of
an independent legal review or renewed upstream-source verification.

## Uniformisation sources in the unconditional submission

Selected `RiemannDynamics/` source is adapted from Will (Ziang) Li's
[RiemannDynamics](https://github.com/will1491/RiemannDynamics), commit
`b3fa37cc0f18a23ea66b654ea3f73eb472129010`. Its complete licence is retained as
[RIEMANN_DYNAMICS_LICENSE](RIEMANN_DYNAMICS_LICENSE). The port updates Lean and
Mathlib APIs, generalises covering second-countability, and adds the
punctured-plane covering bridge and final dynamical application. Original
source headers are retained. New project proofs are identified in their files.

The included `RMT4/` source comes from Will (Ziang) Li's
[RMT4](https://github.com/will1491/RMT4), commit
`7e092cd5e347a1ee01afb165dd6ab043082e0f4d`. Its complete licence is retained as
[RMT4_LICENSE](RMT4_LICENSE); original headers are retained. The uniformisation
argument uses its winding-index and holomorphic square-root development.
The Lean 4.34 port's deprecation edits are listed in
[port-deprecation-updates.json](port-deprecation-updates.json).
Further submission-toolchain adaptations are documented in
[DEPENDENCY_COMPATIBILITY.md](DEPENDENCY_COMPATIBILITY.md).

## Verification tooling

The minimal Palomar metadata validator under `verification/palomar-contract/`
is MIT-licensed, copyright 2026 Kim Morrison. Its
[licence](verification/palomar-contract/LICENSE) and
[provenance](verification/palomar-contract/PROVENANCE.md) are included.
It is development tooling and is not part of the Lean proof's assumptions.
The Comparator runner is adapted from PalomarTemplate at the commit recorded
in its header; the template is Apache-2.0 licensed. The local adaptation limits
Mathlib cache retrieval to the submitted modules' imported dependencies.

## Eremenko–Lyubich constant project and additional Ray modules

The September 2026 singular-limit proof imports the user-supplied streamlined
Eremenko–Lyubich constant project, principally its tract simple-connectivity
theorem. Original source headers, THIRD_PARTY_NOTICES and Ray licence are
retained under `EremenkoLyubichConstant/`. Exact archive provenance, the imported
source closure and compatibility changes are recorded in
`EremenkoLyubichConstant/RECOVERY_PORT.md`. The additional `Ray/` modules retain
Geoffrey Irving's original attribution. Their internal one-dimensional namespace
was renamed to avoid a collision with the independently vendored sphere atlas.

## Additional surface metric modules on the research branch

`RiemannDynamics/Uniformization/HyperbolicSurface.lean` and the three modules
under `RiemannDynamics/Hyperbolic/DiskModel/` are from the same pinned
`b3fa37cc0f18a23ea66b654ea3f73eb472129010` revision cited above. They retain
Will (Ziang) Li's authorship and Apache-2.0 notices. The port replaces deprecated
Lean/Mathlib lemmas and corrects an obsolete introductory comment; mathematical
statements are unchanged. `RIEMANN_DYNAMICS_LICENSE` applies to these files too.

### d8c4abc948663fa5-RMT4_LICENSE

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [2024] [Vincent Beffara]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

### ff3b210438cbaccb-THIRD_PARTY_NOTICES.md

# Attribution

The library depends on the pinned Apache 2.0 Mathlib release. The theorem
statements and source search are documented in `docs/SOURCES.md`; the proof
architecture is in `docs/PROOF_PLAN.md`. The original challenge is acknowledged
there. No HOL Light or EPFL theorem is imported as a trusted replacement for
the Runge proof. See `PROVENANCE.md` for the development process.

## Tau Ceti

Selected Apache 2.0 conformal-mapping proofs are provided by the sibling FunctionTheory project under `TauCeti/`.
See [the provenance and module manifest](../FunctionTheory/third_party/TauCeti/README.md).
They retain their upstream authorship and are checked from source using our
pinned Lean and Mathlib versions.



## DifferentialGeometry source selections for the genus argument

Selected topology, surface-classification, homology and attachment sources are
adapted from [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry)
at commit bafefb7ce5ce7e40417641d67e6e95727b7bba1f, under Apache-2.0.
The exact upstream [licence text](third_party/differential-geometry-bafefb7-LICENSE)
is retained. Source comments identify selections and local adaptations; original
copyright and authorship headers are preserved where present. These selections
are grouped under the topology packages and used by the proper-map/genus
development. They do not constitute a claim to formalise the upstream project.


## ClassificationOfSurfaces triangulation sources

The triangulation development also adapts selected sources from
[mccorvie/classification-of-surfaces](https://github.com/mccorvie/classification-of-surfaces)
at commit e3c7230fe78d7b056a415d9ecae6f77887046b32. The selected Moise
triangulation sources retain their original ClassificationOfSurfaces
contributors' copyright notices and Apache-2.0 licensing. The exact upstream
[licence text](third_party/classification-of-surfaces-e3c7230-LICENSE) is retained.
Imports, module exposure and compatibility with the pinned Lean version are
adapted locally; this does not claim verification of the whole upstream project.


## Kaczynski mathematical works: harmonic analysis sources

The two modules under
packages/External/MCWDClassification/External/KaczynskiWorks/ adapt
TJK/Defs.lean and TJK/Harmonic/Poisson.lean from
[micah541/kaczynski-mathematical-works](https://github.com/micah541/kaczynski-mathematical-works),
commit f1836ae5f3cafb467a3553fe0848f2494ba1978a.
The original TJK formalisation attribution and Apache-2.0 source notices are
retained. The preserved upstream [licence text](third_party/kaczynski-mathematical-works-f1836ae-LICENSE)
is included. Local adaptations change module exposure, import prefixes and
analytical/topological imports for Lean 4.35.0-rc2 compatibility.
This reuse supplies harmonic-analysis definitions and Poisson results;
it does not claim formalisation of the complete upstream project.
