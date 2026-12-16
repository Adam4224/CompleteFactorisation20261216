# Third-party Lean sources

The original code licence at the project root does not replace these terms. The following directories contain source adapted for Lean 4.36.0, including import changes, extracts and module grouping. Retain the copyright headers, notices and licence files. The [pin list](../verification/modern-dependencies.json) gives upstream URLs and full revisions. The [provenance notes](../docs/research-provenance.md) connect each contribution to the proof.

| Source in this tree | Origin and use | Terms |
| --- | --- | --- |
| [arcs-bound](arcs-bound/) | Antonio Mennillo, cyclotomic identities and subfield products. Three adapted files only. | [AGPL-3.0-or-later](arcs-bound/LICENSE) and [NOTICE](arcs-bound/NOTICE) |
| [RiemannJensen](RiemannJensen/) | Axiom Math, Dedekind zeta completion | [Apache-2.0](RiemannJensen/LICENSE) and [NOTICE](RiemannJensen/NOTICE) |
| [PNT](PNT/) | Prime Number Theorem and More, complex analysis | [Apache-2.0](PNT/LICENSE) |
| [KW](KW/) | Xavier Roblot's Mathlib fork, cyclic two-power Kronecker–Weber and quadratic fields | [Apache-2.0](KW/LICENSE) |
| [DZ](DZ/) and [packs](packs/) | Axiom Math, DedekindZetaZeroFree. Unpacked base and grouped proof modules. | [Apache-2.0](DZ/LICENSE) and [pack licence](packs/LICENSE) |
| [ClassFieldTheory](ClassFieldTheory/) | Class field theory sources included with DedekindZetaZeroFree, also used inside the packs | [Apache-2.0](ClassFieldTheory/LICENSE) |

Changes to these sources in the accompanying patches follow the respective upstream terms. Grouped files mark original module boundaries with comments. Each pack starts with the relevant public imports and separates the source scopes. Original attribution in each body is retained. General Lean and Mathlib dependencies are provisioned separately.

## Optional reconstruction

The build consumes the exact checked-in sources. The following steps are for tracing their origin. Use disposable checkouts at the pinned revisions, with the repository root as the working directory.

* In the DedekindZetaZeroFree checkout apply [the abelian port](../verification/modern-abelian-vendor.patch) with Git. Run `python -B verification/pack_zero_free.py PATH_TO_DZ`. It checks source hashes before and after the edits in [the map](../verification/zerofree-436.json), constructs 478 packs from 5,440 modules in memory, and compares every pack and the 59 base sources. The map's historic binary hashes are provenance only. All these modules are built from source here.
* For the three cyclic modules run `python -B verification/extract_kw_two_power.py PATH_TO_MATHLIB_KW EMPTY_OUTPUT` on the pinned fork. The extractor includes the [local unramified compositum proof](../verification/templates/kw_unramified_compositum.lean.in) in the prerequisites. For the fourth file use [the quadratic patch](../verification/modern-kw-quadratic.patch). The four modules are under `OneNormKW`, keeping them distinct from the pinned Mathlib modules. Place the patched quadratic file under `OneNormKW/NumberTheory/NumberField/QuadraticField/`.
* [The arcs patch](../verification/modern-arcs-arithmetic.patch) records the changes to the three arithmetic files. Keep [the upstream licence](arcs-bound/LICENSE) with the source. Extracts in this distribution also have a release attribution line and normalised line endings.

The complete source of each port used by the build is included. No previously compiled project or vendor object is needed.
