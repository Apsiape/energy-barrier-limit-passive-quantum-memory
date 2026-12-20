# Clean-copy receipt

On 19 December 2026 a fresh copy of the Lean sources was built as an outside user would build it: no `.lake`
directory, an empty home directory and cache, the official toolchain through elan, and Mathlib from the public cache.

| Step | Result |
|---|---|
| `sha256sum -c SHA256SUMS` on the copy | OK |
| Source scan (every `.lean` file except `Challenge.lean`) for `sorry`, `admit`, `native_decide`, `ofReduceBool` | none |
| Toolchain | Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc; Lake 5.0.0-src+eb6cafb; elan 4.2.4 |
| `lake exe cache get` | PASS; Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679 |
| `lake build` | PASS, 4,309 jobs; no Mathlib module compiled from source; no `sorry` warnings |
| `lake env lean -j1 -M6144 scripts/Audit.lean` | `PASS 1024 modules, 10318 compiled declarations, 8121 theorem constants`; no axiom other than `propext`, `Classical.choice` and `Quot.sound`; all six declarations of `comparator.json` present |
| Peak resident memory of the Lean and Lake processes | 4.8 GB |

The tested copy differs from this directory only in documentation and comments: `README.md` has since been rewritten
for publication; five build-environment scripts used for the development checks were removed; the install paths in
`evidence/toolchain.log` are now written relative to `$ELAN_HOME`; and the module comment of `Hypotheses.lean` lost
one word ("in this checkpoint"), which changes no declaration. Every other file, including every other `.lean` file,
`lakefile.lean`, `lake-manifest.json`, `lean-toolchain` and `scripts/Audit.lean`, has the same SHA-256 digest as in
the tested copy. This receipt is not listed in `SHA256SUMS`.
