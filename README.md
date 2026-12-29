# gab-family

**Escape and infinite exceptional basins in a balanced family of generalized Collatz maps.**
Formal base of rounds R1 and R2, frozen on 26 December 2026.

José Luis Román Pérez · Independent researcher, Asturias, Spain · ORCID [0009-0007-4342-1592](https://orcid.org/0009-0007-4342-1592)

Versión en español: [LEEME.md](LEEME.md)

## The maps

For non-negative integers a and b, and n ≥ 1,

```
g(n) = floor(3n/2) + a   if n is odd
g(n) = floor(2n/3) + b   if n is even
```

In the shifted variable y = n + 2a − 1 the rule depends only on the single number s = 2a + 3b; a enters only through the shift and the starting point. Seen as a map with six branches modulo 6, the product of the multipliers is 6⁶ = d^d, so the multiplying factors 3/2 and 2/3 would cancel exactly, in geometric mean, if every residue class were visited equally often. That is what "balanced" means here. The case s = 1, which no pair (a, b) gives, is the example of Chris Smyth (1993) in Matthews' survey, where every orbit ends in a cycle.

## A case you can check by hand

Take a = 2, b = 1 and write y = n + 3, so y ≥ 4. Then y goes to 3y/2 when y is even and to floor((2y+6)/3) when y is odd.

- If y = 3m is odd, the next two values are 2m + 2 and 3m + 3. The orbit keeps a multiple of 3 and grows forever.
- If y is even, multiplying by 3/2 until it is odd gives an odd multiple of 3, so it also grows forever.
- If y is odd and at least 7, the next value is smaller but at least 6, so the orbit soon reaches one of the cases above. Only y = 5 is left, and it is fixed.

So every n goes to infinity except n = 2.

## What is proved

For s ≥ 4, a short recurrence decides everything. Start with c₀ = 0. For k = 1, 2, … let pₖ = floor((2cₖ₋₁ + s − 1)/3) and let 2^r be the largest power of 2 dividing pₖ. If r < k, put cₖ = pₖ + c_r and continue. If r ≥ k, this is a *return* at height H = k.

All the results in this table assume s ≥ 4. The *exceptions* are the starting values that do not go to infinity when there is a return.

| | Result | In plain words |
|---|---|---|
| A | Dichotomy | With a return, the starting values whose orbits go to infinity have Banach density one, and all other orbits end in finitely many cycles. Without a return, every orbit ends in a cycle, and again there are finitely many cycles. |
| B | Finite certificate | A return, if any, comes before height 4(s−1). If there is none, a repetition cᵢ = cₖ at or before level 10(s−1)⁴ + 1 certifies it. |
| C | Size of the exceptions | With a return, at most O(X^α) orbits starting in any interval of length X fail to go to infinity, with α = log(3^H − 1)/log(3^H) < 1. |
| D | Speed | With a return, every escaping orbit grows linearly if p_H/2^H is even and at least exponentially if it is odd. |
| E | Infinite basins | For H ≤ 2, and for H = 3 with s odd, the exceptions are finitely many. For H ≥ 3 there is a finite test, for each cycle, of whether it attracts infinitely many starting values. A finite procedure also decides, for each map with a return, whether its exceptions are infinitely many. |
| F | Infinitely many such maps | For every integer k ≥ 0, s = 660 + 2592k and s = 720 + 2592k have a cycle with an infinite basin of density zero. Escape is at least exponential in the first family and linear in the second. For a = 0, b = 220 the cycle is 1389 → 2083 → 3124 → 2302 → 1754 → 1389. |

The small values are different: for s = 0, 2 and 3 every orbit ends in a cycle, and for s = 2 and 3 there are infinitely many 2-cycles. For s = 2 and 3 there is a return, but with p_H = 0, so nothing escapes. That every orbit ends in a cycle there also follows from `GAB7.clasificacion_decidible`.

**Where to find each result in Lean** (all in `lean/GAB_R1_criba.lean`):

| | Main theorems |
|---|---|
| A | `GAB5.clasificacion`, `GAB9.ley_cero_uno_banach`, `GABR2.ascendente_todo_ciclos`, `GAB5.ciclos_finitos`, `GAB10.ciclos_finitos_retorno` |
| B | `GAB7.altura_lt`, `GAB7.clasificacion_decidible`, `GABR2.repeticion`, `GABR2.certificado_valido` |
| C | `GAB8.excepciones_fuerte`, `GAB9.excepciones_intervalo` |
| D | `GAB10.lineal_dos_lados`, `GABR6.cota_primera_entrada` |
| E | `GAB12.excepciones_finitas`, `GAB11.criterio_testigo`, `GABR3.excepciones_correcta` |
| F | `GAB13.familia_660`, `GAB13.familia_720` |

Lean works with integer inequalities. The forms with logarithms and O(X^α) follow from them in one or two steps.

The detailed statements, with all hypotheses, are in the manuscripts in `docs/`. The tables in `docs/` say, for each of the 106 claims, which Lean theorem proves it: 71 are proved directly and 35 follow in one or two elementary steps.

## How it is checked

| Check | Result |
|---|---|
| Lean modules that compile, Lean 4.30.0-rc2 | 24 of 24 |
| Axiom queries, only `propext`, `Classical.choice`, `Quot.sound` | 212 of 212 |
| SHA-256 of the 28 frozen files | 28 of 28 |
| Six proof checkers on the 4 modules that cover all 24: Lean 4.37, Lean paranoid, Nanoda, ConLeche, ConRon and Lean4Lean 4.30. The first two share Lean's own kernel. The other four are external programs, but not fully independent of each other: ConRon is a port of ConLeche, and Lean4Lean a port of the official kernel | 24 of 24 accepted |
| A seventh run, `leanchecker` 4.30, which also uses Lean's own kernel, on the same 4 modules | 4 of 4 accepted |
| The first six checkers on a deliberately false proof | rejected by all 6 |
| Blind readings of main statements by a second AI | 6 of 6 |

No module uses `sorry`, `native_decide` or extra axioms.

**To check the main results you only need Lean 4.30.0-rc2:**

```
lean lean/GAB_R1_criba.lean
```

This file contains, word for word, the code of the 21 modules from N4 onwards. N4 to N16 and the closing modules are cumulative: each one repeats the previous ones, so checking the last one is enough. N1 (three worked cases) needs Mathlib, at the version recorded in `lean/lake-manifest.json`; the other files need nothing else.

`verification/resumen.txt` is the first run and says 23 of 24. The missing check finished later and is in `GAB_N1.lean4lean_fresh.log`. The full account is in `docs/GAB_R1_R2_Multikernel_Verification.md`.

## What is not claimed

- Nothing here proves or disproves the Collatz conjecture or Mahler's problem.
- No mathematician has reviewed these results yet.
- We are not aware of a previous classification of this family, but the search of the literature is not complete. In particular the escape of almost all orbits with infinitely many exceptions of density zero already occurs, for a different map, in Stolarsky (1998). We know that paper from its abstract and from published reviews; we have not yet read the full text.
- Lean checks the proofs of the formal statements. Whether they say what the manuscripts say was checked by comparison tables and blind readings, not by a person.

## How it was made

The question and the direction are mine. The proofs, the Lean modules and the checks were developed with three AI systems: ChatGPT ("Dodo") coordinated and audited, Claude wrote most Lean modules and the comparison tables, and Gemini made blind audits. I compiled the modules and ran the checks on my own computer.

## Related work

- K. R. Matthews, *Generalized 3x+1 mappings: Markov chains and ergodic theory* (2010), Example 8.8, due to C. Smyth.
- G. M. Leigh, *A Markov process underlying the generalized Syracuse algorithm*, Acta Arith. 46 (1986), 125–143. These maps belong to his class, with an infinite Markov chain.
- K. B. Stolarsky, *A prelude to the 3x+1 problem*, J. Difference Equ. Appl. 4 (1998), 451–461.
- G. Venturini, *Iterates of number theoretic functions with periodic rational coefficients*, Stud. Appl. Math. 86 (1992), 185–218.

## Language

The manuscripts, the comparison tables, the bibliography record and the comments in the Lean files are in Spanish. The verification record is in English. An article in English is in preparation. In the manuscripts, [D] marks a proof, [E] a computation, [F] a clarification and [H] an open point. "Dodo" is the name we use for ChatGPT.

## Contents

```
lean/            24 Lean modules (N1 … N16 and eight closing modules)
docs/            manuscripts R1 and R2, comparison tables, bibliography and verification records
verification/    hashes, checker results and logs
scripts/         the script that runs the six checkers (written for the author's folders; adapt the paths)
```

## License

Code in `lean/` and `scripts/`: MIT. Texts in `docs/`: CC BY 4.0.

## How to cite

Román Pérez, J. L. (2026). *gab-family: escape and infinite exceptional basins in a balanced family of generalized Collatz maps* (v1.0.0). Zenodo. DOI: [10.5281/zenodo.25772699](https://doi.org/10.5281/zenodo.25772699).

## Acknowledgements

I thank Keith Matthews for answering my questions, for sending me a copy of Venturini's 1992 paper and for his kind encouragement. He has not checked these results, and any mistakes are mine.
