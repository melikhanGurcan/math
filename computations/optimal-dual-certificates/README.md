# Reconstructing the multipliers with rational arithmetic

Run from this directory with the Python 3.11+ standard library.

```sh
python3 -I -B check.py > observed.json
diff -u expected.json observed.json
```

The calculation solves a fixed square system for the primal witness, computes every row slack and solves the cancellation and normalization equations on the active set. It checks 258 corners of three boxes and 277 additional points. The 508 singletons and 27 segments count the selected inputs only. They estimate no probability. The five negative tests check normalization, signs, the optimality gap, cancellation and the slack of row 24. The [formal proof](../../lean/) treats the continuous domain.

The checker and the Lean files are distinct implementations of the same stated model. Matching outputs cannot exclude shared specification errors.

## Endpoint supplement

[Proof and witnesses](endpoints/ENDPOINTS.md) · [Formal statements](../../CONTENTS.md#supplement-on-endpoint-certificates)

The second check uses the matrix and linear solver from `check.py`. It reconstructs the proper supports and rejects five deliberately altered inputs. From this directory run

```sh
cd endpoints
python3 -I -B check_endpoints.py > observed.json
diff -u endpoints.json observed.json
python3 -I -B verify_supports.py > observed-subsets.json
diff -u subsets.json observed-subsets.json
```
