# Paired Dialytika differential fixtures

This standalone test suite is pinned to [the public Lean observer at 0c0128c](https://github.com/richard-phillip/solveathome-twin-primes/blob/0c0128c8766a38dce93276f7bd30ba7a06dcede4/lean/Core/PrimeDialytika.lean). It does not presume a Rust crate exists. The Rust harness is a small integer reference for the fixture domain; it is not a port or a performance implementation. The 12 golden rows were generated independently with a Python integer oracle, then checked against the Rust reference.

From repository root, no Cargo project or third-party crate is needed:

    rustc --edition=2021 -D warnings --test validators/dialytika/differential.rs -o /tmp/dialytika-fixtures
    /tmp/dialytika-fixtures

With the public Lean project available:

    cd lean
    lake build Core.PrimeDialytika
    lake env lean ../validators/dialytika/PublicObserver.lean

## What the outputs distinguish

- Raw periodic openness is a divisibility test at both flanks, not an ordinary primality or certification verdict.
- The certificate range uses the contiguous watermark w and the strict condition t+1 < (w+1)². With w=4, centre 24 has right flank 25 exactly at the excluded boundary. Seeing rank 10 while the watermark is still 5 must not certify centre 48 as open.
- The public observation input for centre t≥2 is actuate(t−2), whose state is at t−1. For centre 30 the observer is at 29, independently of the earlier sieve watermark 5.
- The proposed Rust latch contract preserves the already certified (29,31) pair when harmonics for 29 turn its raw bit off: packed bits move from 3 to 2, not to 0. This contract is exercised by the independent integer reference, not attributed to an API already present on the pinned public branch.
- Ordinary primality in the public observer is kept separate from the optional 0/1 model seed convention. A raw self-hit on one of the twin prime flanks is not a proper divisor.

When dialytika-rs is published, keep its code independent of this reference and compare its output with golden.json at the 12 fold/centre inputs (or invoke the checks from its own integration-test target). These fixtures do not test any as-yet-unpublished implementation or establish any unbounded supply of certified twin centres.
