# Separate check

A second implementation, written from the text of an earlier version of the paper.
Corrected on 24 December 2026. See the top-level README. `python3 ../verify.py --second` runs the proof part.

| File | Purpose |
| --- | --- |
| recursion_v1.cpp | Section 5 with base layer k only. Closes nearly all n >= 300 |
| recursion_v2.cpp | Section 5 with all base layers and a finer parameter search. Closes every n from 30 to 299 except 32 |
| cert_ref.py | Exact rational check of the certificates (needs gmpy2) |
| itest.cpp | Interval operations against quadruple precision |
| fam.cpp | Lemmas 4.2 and 4.3 as coded, on r-of-(2r-1) families |
| neg.cpp | Starting density bound multiplied by the environment variable NF (try 0.9, 0.8). The program must then leave the case open |
| truth.py | Semidefinite constraints on real families with n = 8 to 12 |

recursion_v2.cpp took from the main program the idea of limiting densities to the range still possible. The rest was written without it.
Build with `g++ -O2 -march=native -ffp-contract=off -frounding-math`.
Usage: `recursion_v1` or `recursion_v2 n0 n1 step allbases stepcells stride mincell`.
