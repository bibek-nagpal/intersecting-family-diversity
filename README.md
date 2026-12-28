# An alternative proof of the maximum diversity bound for intersecting families with 4k <= n < 6000

Author: Bibek Nagpal. Not peer reviewed.

`paper/main.pdf` is the paper. The other folders hold the programs and certificates on which its proof depends.

## The theorem is not new
- Leilei Zhang proved it for n >= 6000: [arXiv:2612.08871](https://arxiv.org/abs/2612.08871). The proof here follows Zhang's strategy.
- [wispiANt/lean-proofs](https://github.com/wispiANt/lean-proofs/tree/main/frankl-wang-diversity) (16 December 2026) gives a Lean 4 proof for all
  n >= 4k, with the equality cases.
- [RoaminS/max-diversity-lean4](https://github.com/RoaminS/max-diversity-lean4) (Romain Kocupyr, 23 December 2026) gives a Lean 4 proof of the
  bound for all n > 4k.

This repository gives a different, computer-assisted proof for 4k <= n < 6000. It was found without knowledge of the two Lean proofs.

## Reproduce everything
```
pip install numpy==2.5.3 gmpy2==2.3.2
python3 verify.py                 # main programs, every n from 16 to 5999
python3 verify.py --second        # separate implementation, every n
python3 verify.py --sample        # quick test on 68 values of n, about 30 seconds
```
Needs Linux, g++ (13.3 used) and Python 3 (3.13 used). `verify.py` compiles the programs, checks the certificates, runs
the recursion for k = floor(n/4) and exits with status 0 only if nothing failed and every n is covered. It does not read
the logs. The logs in `logs/` are the output of the two full runs of 24 December 2026.

## Contents
| Path | Purpose |
| --- | --- |
| paper/ | The paper: PDF, LaTeX source and figure |
| code/recursion.cpp | Section 5 of the paper, in interval arithmetic |
| code/check_cert.py | Section 6, checks certificates in exact rational arithmetic |
| code/cert.py | Finds certificates (needs cvxpy, clarabel, python-flint). Not needed for checking |
| code/indep.py | Section 5 again in 120-bit ball arithmetic: `python3 indep.py n k cells allbases [parameter file]` (needs python-flint, scipy) |
| code/sanity.py, sanity2.py | Test the inequalities on real families |
| code/check_lemma4.py | Tests Lemma 3.2 and Step 1 of its proof on small cases |
| certificates/ | `c_n_k.json` proves the pair (n,k). `bounds_n.json` gives certified lower bounds d_t |
| second-check/ | Separate implementation of Sections 5 and 6, and its tests |
| logs/ | `main_*`, `second_*`: full runs. `indep.txt`: runs of indep.py |

Certificate format: `steps` is a list of semidefinite duals. Each has the assumed bounds `d`, the improved layer `target`
(null in the final step), and multipliers `y` (equations) and `lam` (inequalities) as hexadecimal floats, in the order in
which `check_cert.py` builds the lists `eq` and `ge`.

## Corrections of 24 December 2026
- `second-check/recursion_v1.cpp`, `recursion_v2.cpp`: the upper bound for H was evaluated only at the upper end of a cell,
  which is wrong where the trivial bound applies. The bound for the integrality term lacked a monotonicity condition.
  Both are fixed, and all n were run again.
- `code/recursion.cpp`: a density equal to the Erdos-Ko-Rado cap no longer counts as a contradiction. The cap is rounded up,
  so earlier results were not affected.
- `code/indep.py` got the same strict comparison. `logs/indep.txt` is from before that one-character change.
- All programs now report failure through their exit status, and the main certificate checker no longer relies on `assert`.
