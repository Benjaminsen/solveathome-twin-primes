# Lean audit of Euclid IX.20

<!-- ledger
id: Q-euclid-markov-implementation
status: ANSWERED
todo: none
parity: The single-prime proof uses decidable natural-number primality, finite totient identities and a prime divisor of a coprime lift. Its conclusion concerns ordinary primes.
question: Does the Lean transition system faithfully encode the prime-witness argument of Euclid IX.20?
verdict: Lean checks the Euclidean prime-witness argument using a finite totient invariant on reachable deterministic states. The proof takes the least prime factor of a coprime lift r + 2P, where P is the product of primes scanned through N + 1. The transition can be viewed as a Markov chain with point-mass transitions.
-->

Reviewed the working copy of `lean/Euclid/Infinitude.lean` on 2026-12-17
at base commit `85bc9a1`. Rechecked the latest revision with SHA-256
`a2ceba938659a38c7b81824926ec5838fc513e7bbf405f68cf91b3fa55f6470c`.
It matches the first audited revision after reversing a docstring edit and
a line wrap. The docstring now identifies `1/p` as the removed fraction.

Euclid takes the least common multiple of the listed primes and adds one.
A prime divisor of the resulting number is coprime to the common multiple,
so it lies outside the list. Scanning through `N + 1` includes every prime
at most `N`, which suffices for the Lean formulation. [Elements IX.20](https://mathcs.clarku.edu/~djoyce/elements/bookIX/propIX20.html)

Starting at `(t, supply, period) = (1, 1, 1)`, `actuate` increases `t` at
each step. If the new `t` is prime, it multiplies the period by `t` and
the supply by `1 - 1/t`. A composite step preserves those two quantities.
The period is therefore the product of the primes through `t`, and
`actuate_invariants` proves that those are exactly its prime divisors.
In the prime branch the new prime is coprime to the old period, which
justifies the multiplicative totient step. The theorem proves
`supply > 0` and `supply * period = φ(period)` at every finite step.
[Transition and invariants](../lean/Euclid/Infinitude.lean#L33-L179)

In `euclid_infinitude N`, let `P` be the period after `N` transitions.
Positive `φ(P)` gives a residue `0 ≤ r < P` coprime to `P`. Then
`m = r + 2P` is at least two and has the same gcd with `P` as `r`.
A common prime factor of `m` and `P` would divide one. Since every prime
through `N + 1` divides `P`, the least prime factor of `m` exceeds `N`.
When `P = 1`, the residue is zero and the lift is two.
Mathlib's `minFac_prime` comes from the finite
least-factor algorithm. [Witness proof](../lean/Euclid/Infinitude.lean#L187-L234)

The map `s ↦ advance s (observe s).1 (observe s).2` depends only on `s`.
Assigning probability one to its output gives a deterministic Markov
transition. Lean implements the state map and its iteration. The
invariants apply to `actuate`. Supplying `primeNode` and shadow `1`
directly to `advance begin` yields zero supply.

`lake build` and direct elaboration with
`lake env lean Euclid/Infinitude.lean` passed. `#print axioms` for both
theorems reported only `propext`, `Classical.choice` and `Quot.sound`.
The transitive dependency check reached `actuate_invariants`,
`Nat.totient_mul` and `Nat.minFac_prime` and excluded Mathlib's
`Nat.exists_infinite_primes` and `Nat.not_bddAbove_setOf_prime`.
As a control, the latter's dependency graph reached the former.
Lean also checked the period-one lift, the first four transitions and
the out-of-scope direct call above. This is a finite-stage invariant and
an ordinary-prime infinitude theorem.
