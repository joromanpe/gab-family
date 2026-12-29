# GAB R1 and R2: multikernel verification record

**Project:** Family of generalized Collatz maps (GAB)  
**Author:** José Luis Román Pérez  
**Record prepared:** 29 December 2026  
**Verification environment:** Zorin OS, x86-64 Linux  
**Scope:** Frozen R1 and R2 only

## 1. Scope and result

The frozen base consists of 24 Lean source modules and four documents. All 28 SHA-256 checks matched on the author's computer. The source modules were compiled with Lean 4.30.0-rc2 (commit `3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc`).

Four modules were selected for the additional kernel checks: `GAB_N1`, `GAB_N2`, `GAB_N3` and `GAB_R1_criba`. The source comparison reported before the run established that the last module contains the material of N4 through N16 and the eight closing modules. Together, the four targets cover the frozen development. This is coverage by four representative targets, not 24 separate runs of each checker on each source file.

All four targets were accepted by each of the six checking configurations below. A separate run with Lean 4.30's `leanchecker` accepted all four targets as well. A deliberately invalid theorem was rejected by all six main checking configurations.

## 2. Checking configurations

The four compiled modules were exported with `lean4export` built for Lean 4.30. The exports contain named declarations defined in each target module and the dependencies needed to check them. The selection excludes internal-detail names, names with numeric components and names with macro scopes. The script `gab_verificadores.sh` used `lake check --from-export ... --paranoid` from Lean 4.37.0-rc2 for the first five configurations. Lean4Lean was run separately with the version built for Lean 4.30.

| Configuration | Implementation | Input |
|---|---|---|
| Lean 4.37, default | Official Lean kernel | NDJSON export |
| Lean Paranoid | Official Lean kernel, paranoid configuration | NDJSON export |
| Nanoda | External kernel written in Rust | NDJSON export |
| ConLeche | External kernel written in Lean | NDJSON export |
| ConRon | Rust port of ConLeche | NDJSON export |
| Lean4Lean 4.30 | External kernel written in Lean | Lean 4.30 compiled module |
| `leanchecker` 4.30 (additional) | Official Lean kernel | Lean 4.30 compiled module |

The default and paranoid configurations and the additional `leanchecker` run use the official Lean kernel family. Nanoda, ConLeche, ConRon and Lean4Lean use external kernel implementations. ConRon is derived from ConLeche, and Lean4Lean is a port of the official kernel. The seven checking configurations must therefore not be described as seven independent implementations.

For the implementation descriptions, see the Lean reference manual, [External Kernels](https://lean-lang.org/doc/reference/latest/External-Kernels/), and the [lean4checker documentation](https://github.com/leanprover/lean4checker).

## 3. Results

| Target | Lean 4.37 | Lean Paranoid | Nanoda | ConLeche | ConRon | Lean4Lean 4.30 |
|---|---|---|---|---|---|---|
| GAB_N1 | Pass | Pass | Pass | Pass | Pass | Pass (follow-up) |
| GAB_N2 | Pass | Pass | Pass | Pass | Pass | Pass |
| GAB_N3 | Pass | Pass | Pass | Pass | Pass | Pass |
| GAB_R1_criba | Pass | Pass | Pass | Pass | Pass | Pass |
| Malo (invalid control) | Reject | Reject | Reject | Reject | Reject | Reject |

The original report, dated 26 December 2026 at 23:11, records 23 acceptances out of 24. It records no verdict for GAB_N1 under Lean4Lean, with exit code 139. This was an abnormal termination, not a rejection of a proof. The other three Lean4Lean runs completed successfully after being repeated with `--fresh`.

A separate follow-up run used:

```text
lean4lean --fresh GAB_N1
```

It returned exit code 0 after 42 minutes and 52.490 seconds. The final line of its log is:

```text
checked 464697 declarations
```

The check includes library dependencies. The follow-up log is `GAB_N1.lean4lean_fresh.log`. Its SHA-256 digest is included in Section 6. The original report has been retained as evidence of the first run; the follow-up supplies the missing verdict.

The additional `leanchecker` 4.30 log records acceptances for all four targets. No negative-control run for this additional configuration is recorded on Zorin.

| Final tally | Result |
|---|---:|
| Main target checks | 24/24 accepted |
| Main target checks rejected | 0 |
| Main target checks without verdict | 0 |
| Invalid control | 6/6 rejected |
| Additional leanchecker checks | 4/4 accepted |
| Successful target checks across all seven configurations | 28/28 |

The invalid control was an artificially constructed declaration of `False` with `True.intro` as its value, inserted without the normal kernel check. Its rejection tests that the checking procedure can detect this invalid declaration. It does not constitute a general proof of checker soundness.

## 4. Declarations and axioms

The export report gives the following counts. The second count is the number of declarations reported by ConLeche, including dependencies. It is not a count of theorems written for this project.

| Target | Selected names | Declarations | Reported axioms |
|---|---:|---:|---|
| GAB_N1 | 15 | 11,081 | propext, Classical.choice, Quot.sound |
| GAB_N2 | 38 | 1,693 | propext, Quot.sound |
| GAB_N3 | 50 | 1,777 | propext, Quot.sound |
| GAB_R1_criba | 514 | 4,083 | propext, Classical.choice, Quot.sound |

These counts have overlapping dependencies and should not be added to obtain a count of distinct verified declarations.

All four compilation logs are empty. Their SHA-256 digests match that of an empty file, so no compilation diagnostics were recorded, including the usual warning for a `sorry`. The axiom reports also contain no `sorryAx` dependency.

The frozen R1/R2 record also reports 212 axiom queries with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The manuscript comparison covers 106 statements: 71 direct matches to formal results and 35 consequences of formal results. There are no partial matches.

## 5. Evidence and limits

The original records are in the verification directory. The working directory on Zorin is `DODO-MATH/proyectos/gab/verificadores_R1_R2` under the author's home directory. The principal records are `resumen.txt`, `leanchecker.log`, `GAB_N1.lean4lean_fresh.log` and `SHA256SUMS_verificadores`.

The checks establish acceptance of the submitted formal declarations by the stated checking configurations. They do not establish that the manuscript statements match those declarations, that the results are new, or that the article has undergone peer review. The separate manuscript comparison addresses the first question. This record includes no result from R3 or any later development.

This record was prepared from the author's terminal output, the checking script and the earlier frozen-base report. The SHA-256 values below are transcribed from the supplied records. No new kernel runs or byte-level checks of the artifacts were performed when preparing this record. The original logs and manifest remain the primary evidence.

## 6. SHA-256 digests

### Source files

The following four digests appear in `leanchecker.log`. The full frozen-base manifest provides the remaining source and document digests.

```text
6d38b7876ba08e73db50cab29e2113a92864633171bca98e9cb894acf4248020  GAB_N1.lean
be0c5128a8223e532a4adceea2651f10c9db3e28f68a87e11837325a38bc2ca2  GAB_N2.lean
0e071e63b6a40286f87220443241a5597bc551c07daa15a20468520ed836f1dc  GAB_N3.lean
bb478a44e9b45fbd3c83735a249134ee7a0b65fcf810adaabb3de70e09d7b8f9  GAB_R1_criba.lean
```

### Compiled modules, exports and logs

The following 24 entries are the supplied contents of `SHA256SUMS_verificadores`. The digest beginning `e3b0c442` is the SHA-256 digest of an empty file. In particular, the empty initial GAB_N1 Lean4Lean log is not evidence of acceptance. The successful follow-up log is a separate entry.

```text
bad5a1c69b350c6270a27576edd941fd43e4d8062e0c17ca761d4a34893b0bab  GAB_N1.olean
8f73ddbaa8bf46a4d932bd2acd6e0842e1fb20d89936e99e859592ee80f116f8  GAB_N2.olean
83fee39fd6f163a0592a1626f263aac722070a64d2d840413cc6bd1c6cbcbe67  GAB_N3.olean
35ea48f918ce668a02779e7ab5d5d0808f21874e6bddfb0ba3a3dd151c6372dd  GAB_R1_criba.olean
bbb052ed34d59825918bd771501ab78e6bc51c0a1fed6cf5e2ba539d0f3b622e  GAB_N1.ndjson
8872dab56deed31eaf954cc75bd132dfc79f9094a42038838931db09e6e0a683  GAB_N2.ndjson
6d229b086a6477fc3a069ae8136ee30ed4add3fd03fe9a04d2c0e5b526ef83a9  GAB_N3.ndjson
9fb2c2b4aff84ddc666726d1903614e4abb1cc36d3f97eacf05d35bc02ad43a1  GAB_R1_criba.ndjson
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  GAB_N1.compila.log
708e04e0f782f62f81726bde44d06af29227aa3b2c237293570c287f3a18aa14  GAB_N1.lake_check.log
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  GAB_N1.lean4lean.log
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  GAB_N2.compila.log
53ae6362a51cbd31ea5ea0866abd766627690700a4836878437faa180437cad7  GAB_N2.lake_check.log
893da64a005157815634131541c45c0c81a39263d5427c67df832b7bfd49bc41  GAB_N2.lean4lean.log
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  GAB_N3.compila.log
68446e2ce8a62fee3c46a7000b5c3b85027eb8947294ddb8de06ca14b8cf6067  GAB_N3.lake_check.log
af9e461c1109a177d195d2730755dfdf7059b81a103eb6a8640b03a39b4a25e0  GAB_N3.lean4lean.log
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  GAB_R1_criba.compila.log
5768bfc9fecdc0fa8e714140fedeb8d91b4ba8167eae23136591877e9dce34ad  GAB_R1_criba.lake_check.log
720448a35ea97c07ae324dfa9a15db55d02a7ea2a20ebeb712090957d22ad6af  GAB_R1_criba.lean4lean.log
72b9426effa359ae17c116b81b2f25d8bb383289e6d5bdef04b7be1239daab3c  leanchecker.log
8a3200357625837a54b341c692651c848b6e62c08f18193fc113b12c0d22d87f  Malo.lake_check.log
1c4a398e4f84d2515d4d512c3bb3d7b6f32ac43b1b6904a64d0d311fec0a0e2d  Malo.lean4lean.log
9aa6505d65d418e0a31ab16cbe04dad1cd49a416ffbeaa2707890b82190f6561  GAB_N1.lean4lean_fresh.log
```

On a complete copy of the verification directory, the original manifest can be checked with:

```sh
sha256sum -c SHA256SUMS_verificadores
```

This checks file integrity. It does not rerun Lean or any external checker.
