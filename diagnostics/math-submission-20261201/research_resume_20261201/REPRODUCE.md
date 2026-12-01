# Reproduce the exact arithmetic certificates

Run from this extracted directory with Python 3 and its standard library.
No third-party Python package, Lean installation, network connection,
GitHub credential, or parent repository checkout is required for these checks.

    python3 -I -S task1/mod15_potential_audit.py
    python3 -I -S task3/ray_inverse_audit.py
    python3 -I -S task3/endpoint_bound_audit.py
    python3 -I -S task2/budget_packing_check.py
    python3 -I -S task2/branch_forcing_certificate.py
    python3 -I -S task2/floor_branch_charge_check.py
    python3 -I -S root/exact_forest_potential.py --output forest_replayed.json
    python3 -I -S task2/exact_forest_independent_check.py

On systems where the command is named python rather than python3, use python.
The independent checker reads the bundled root certificate and checks it with
trial division, factor stripping, and a geometric tail split different from
the generator. It does not import the generator.

The replayed JSON must equal root/exact_forest_potential_certificate.json.
The final root verification did this byte comparison and recorded the result.
All eight checks above returned exit code 0 in the recorded environment.

The Python checks are not Lean kernel checks. In particular the general
prime-ray irrationality theorem and the explicit endpoint cap are justified
by the complete mathematical proofs, not by testing finitely many examples.
The endpoint audit never evaluates the enormous B_j bound numerically.

See README.md for the results and remaining obstacle, verification.json for
the exact verification scope, and SHA256SUMS for the included files.
LEDGER_APPEND_PENDING.md records the unsubmitted research-ledger append.
