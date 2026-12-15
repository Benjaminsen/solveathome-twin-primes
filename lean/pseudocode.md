# Twin Primes Pseudocode

Using four primality states and operating solely within frequency space, that is, on the Понтрягин/van Kampen dual, of a globally coupled harmonic factory, it can be observed that the progressively finer angular resolution of upcoming factors and global coupling of the harmonics <!-- ✂️ XXX deleted positional incorrectness ✂️ --> <!-- ✂️ transits to positions are prohibité, stay on dual my friend ✂️ --> preserves open twin-slot classes on every finite cycle $\mathbb{Z}/L\mathbb{Z}$ ($p - 2$ survive per odd prime $p \ge 3$, $\rho_{\ddot c} > 0$), while proving unbounded survivors inside the positional effective range $t + 1 < (r + 1)^2$ (`UnboundedOpenCentresInEffectiveRange`, hence twin-prime infinitude) remains **OPEN** (`Core.Orchestrator.twin_primes_unbounded_of_open_centres` is conditional on that premise).

Compact finite-graph chain proved in `lean/Core/`:

1. **Seed:** Start at `r = 2`, period `L = 2`, open set `D₀ = {0 mod 2}` (`|D₀| = 1`).
2. **Branch:** At step `m > 2`, either `m` decomposes / is composite-covered (`obs7_decomposeRight_preserves_object_beats` / `composite_between_primes_inert`: no beat changes, `D` preserved) or prime `p ∤ L` subdivides `L ↦ pL` (`nextPrime`).
3. **Non-exhaustion:** Each prime `p ≥ 3` closes only `2` of the `p` lifted copies (`±1 mod p`), leaving `p - 2 ≥ 1` surviving open classes per parent (`obs3_surviving_copies_count`, `obs7_fullTransmittance_pos > 0`).
4. **Certificate:** Any open `t ∈ D` (`t ≥ 3`) inside `t + 1 < (r + 1)^2` under `CoversTwinPrimesThrough` is a permanent twin-prime centre (`twin_certifies_prime_pair`, `twin_certified_never_invalidated`).

**[Open bridge]** Steps 1–4 do not force a surviving centre into `t + 1 < (r + 1)^2` beyond every bound; `twin_primes_unbounded_of_open_centres` proves twin-prime infinitude conditional on `UnboundedOpenCentresInEffectiveRange`.

## Definitions


1. define the dipole group `blackboard-b` : [0, 1] in blackboard-t, where the two states are closed = 0 at psi = 0 and open = 1 at psi = pi.

2. transpile semantic definition  `prime` test of natural `t` with output domain in blackboard-b  “divisible only by one and self”. intentionally decline “and one is not self” as unecessary here.

3. label a `harmonic factor`: an oscillator for a given natural `n` with period n and a fixed rotational coupling to a single variant U(1) `t`, where t is in blackboard-n, and convenience label `u` = 1/n, d-theta-sub-n observed at t = 2 * pi * u, theta-sub-n = 2 * pi * t * u.

4. define the `phase` in blackboard-c of harmonic-factor-sub-n observed at natural t in blackboard-n as psi-sub-n at t = natural-exponent of {2 * pi * i * t * u) strictly within blackboard-c, where the absolute value of psi-sub-n of t = 1.
     $$\psi_n(t) = e^{ 2\pi i t u} \in \mathbb{C}, \qquad \vert{}\psi_n(t)\vert{} = 1$$

5. label the `spectral shadow` of each harmonic factor n as the scalar: unorm part of the unit circle that are multiples of that factor n, which is bijected to the countably infinite such multiples but in frequency space, that is, on the dual. We label the `spectral transmittance` of a harmonic factor as one less its spectral shadow.

6. The spectral shadow, a unorm scalar in blackboard-t, of harmonic oscillator `n=1` is 1.00. All naturals are factors of 1. With this unorm on T, we contain all countably infinite naturals.

7. define `beat` as a 2D dipole `blackboard-b × blackboard-b` and label its two dipoles `prime-bit` and `rest-bit`:

     |                     | Prime-closed = 0   | **Prime-open** = 1   |
     | ------------------- | ------------------ | -------------------- |
     | **Rest-open** = 1   | Complex            | Certain future prime |
     | **Rest-closed** = 0 | Observed composite | Observed prime       |

     Looking at the computed values for mapping and verification:

     |               | rest | prime | value | phase |
     | ------------- | ---- | ----- | ----- | ----- |
     | hit-composite | ⚫️    | ⚫️     | 0b00  | 0     |
     | prime         | ⚫️    | ☑️      | 0b10  | pi/2 |
     | Prime-rest    | ☑️    | ☑️     | 0b11  | pi    |
     | complex-rest  | ☑️    | ⚫️    | 0b01  | 3pi/2 |

8. define `beat-value` operator that returns an integer between zero and three = 1 * rest-bit + 2 * prime bit.

9. define `beat-rotate` mutating operator: each quarter-turn ($\pi/2$) of a beat flips one dipole bit `hit -> primeNode -> primeRest -> complexRest -> hit.

10. define a pure `beat-fold` function that takes only two beats and zero context, yields complex-rest `iff` both rest bits are 1, otherwise hit.

11. define `ostinato`, a finite cycle of beats representing a factor or folded factor series on $\mathbb{Z}/p\mathbb{Z}$, paired with a record of the largest rank that has in fact been folded into the series. We will not require that the largest folded factor be prime, though by consequence of other components in our machine, we will only see prime numbers in the record.

![Ostinato 3](figures/ostinato-3.png)

We use the humanspeak shorthand “rollout” and verb “roll out” to mean materializing an ostinato into positional space, enumerating its state forall t. We will not implement the universal iterator in lean; in our examples, we perform a finite roll of an arbitrary five measures. The operator is not necessary for the proof, only to illustrate it to humans and similar.

To directly observe the primality of t, we must fold as defined below the relevant factors as defined above; if we reach t and one or more harmonic factor’s state is at rotational identity (observed hit) at that position, then t is composite. But if all factors have nonzero phase at that position, the number is prime.

![Effective range in plan and in axonometric projection](figures/effective-range-2d-and-3d.png)

> There is a hidden contrast here, that one need not directly observe all the way to t to determine its primality. With the beat defined as complex-binary, we observe that we can perfectly forecast the primality of future naturals up the the limits of the effective range.  _We labeled this state `beat` where “rest bit”,  positive energy in the uncertainty bit keeps the hit or gap state in superposition. “positive” and “negative” in superposition separately_; rest-prime necessarily manifests as prime once the observation reaches that location.

The last observation may seem odd or perhaps trivial to a human, if “we” narrate ourselves as imperators of the machine; but strictly speaking, what is meant is that when the machine is at state t, the primality of some range of naturals larger than t is already determined; and as a reminder, the state of the machine is deterministic forall t, and that it isn’t necessary to search for primes starting at n. The forward range of effectivenss for a given+fixed set of factors is the basis for euclid’s infinitude, elements 9.20. Since the proof targeted infinitude of primes without more, there was no need for a decompose step in the factor subdivision; or to look past the first prime encountered; outside our relevant factors and larger than t itself, but within our effective range.

12. define the pure `ostinato-decompose-right` function (`Core.Ostinato.decomposeRightPair` / `decomposeRight`) for two ostinatos `object` and `incoming`, each of arbitrary natural periods `l` and `r` respectively: find the **first** (least) common factor `d` (`2 ≤ d < r`) dividing both `l` and `r`, and **then** check that `1 < r / d`, both `factor d` and the cofactor `factor (r / d)` are already covered by `object`, and `incoming` is pure (`factor r`) or already covered by `object`; if those checks pass, return `d`-factor’s unit ostinato; otherwise return `incoming` (Lean returns `none` from `decomposeRightPair` without continuing to larger divisors if the smallest common divisor `d` fails coverage). Notice `r / d ≤ r` (and `d < r`).
       [footnote1: by practical consequence of other comonents of the machine, we will not need to test whether the factors have already been folded since we are are searching with an imperative iterator; however, the fold is commutative so that a particular search order is not necessary.] [footnote2: this will introduce reundant hits, i.e. multiple nontrivial factors for some composites, but that we immediately degenerate them with the beat-fold function so there is no effect.]

![Fold 6 ← 4 from the input ostinatos through decomposition to the result](figures/fold-6-4-decomposition.png)

13. define the pure `ostinato-fold-left` function (`Core.Ostinato.foldLeft`), which takes two ostinatos `object` and `incoming` of arbitrary natural periods `l` and `r` respectively:

     1. Compute `incoming-decomposed` (`unit`) by `ostinato-decompose-right`, label length `r-decomposed`.
     2. Compute `span = lcm(l, r-decomposed)` and `subdivisions = span / l`.
     3. Compute `object-fill` as `object` repeated `subdivisions` (`span / l`) times. Notice this will create additional gaps in the sequence: equal to `incoming-gaps` times one less than `subdivisions`.
     4. Compute `incoming-fill` as `incoming-decomposed` repeated `span / r-decomposed` times.
     5. Fold the two fills pairwise across `span` by `beat-fold`, tallying `gaps_created = copied_gaps - copied_gaps / subdivisions`, `gaps_filled`, and `net_gaps = gaps_created - gaps_filled`, setting `largestFoldedRank = max object.largestFoldedRank incoming.period`, and reducing the raw `span`-length cycle via `fromCycle` to its shortest repeating period `p ∣ span`.

![Fold 2 ← 3 from the input ostinatos to the result](figures/fold-2-3.png)

![Five-measure rollout of Fold 2 ← 3](figures/fold-2-3-rollout.png)

14. define the `harmonic-factory` as the countably infinite set of all harmonic factors, all globally coupled to the same single variant U(1), here restricted to naturals but not necessarily so.

![Axonometros thumbnails showing the spiral, plan, and tuning forks](figures/axonometros-thumbnails.png)

15. define the minimum range (not minimum set) of `relevant-factors` within the harmonic factory necesssary to query the primality at observation t, which is `all factors 2..sqrt(t)` inclusive, where the square root is impliedly downcast via a pure integer floor operator.

> **Lean scope note (Definitions 3–15):** Lean (`Core.Beat`, `Core.Ostinato`, `Core.SoloOrchestrator`) formalizes the discrete 2-bit dipole (`BitVec 2`), pure `fold`, `decomposeRightPair`, `foldLeft`, `fromCycle`, exact rational `spectralTransmittance : ℚ := 1 - 1/n`, and `CoversPrimesThrough` / `inEffectiveRange`. The continuous $U(1)/\mathbb{C}$ phase model ($\psi_n(t) = e^{2\pi i t u}$, unit-circle measures in Definitions 3–6, 14), `beat-value`, and `beat-rotate` (Definitions 8–9) are conceptual descriptions not formalized in `Core/`.

### Observations

1. Observe that by construction, the folded ostinato encompasses all natural units because it is a view to the dual. 
2. Observe that by construction, meaning excluding 1 per “other than one and self”, there are no factors that have period 1, and so that no matter how many folds we perform, that beat will always be empty. (But that the subdivided copies, not in this position, will eventually intersect the factory and become prime.)
3. Similarly, repeating our starred message verbatim:
     > A new prime forces a fold because the old cycle can’t distinguish its phases yet. The fold makes those phases visible, and the incoming prime closes only the phase where it hits.
     >
     > Take one gap at beat $a$ in an accumulator of period $L$. When a new prime $p$ enters, that gap appears at
     > $$a,\ a+L,\ a+2L,\ \ldots,\ a+(p-1)L.$$
     > Since $p$ does not divide $L$, these copies land in **all $p$ distinct phases modulo $p$**. In ordinary Fold, the incoming prime closes exactly one of those phases, the multiple of $p$. So each old gap gives rise to **$p-1$ new copies and only one closure**. With 2 already in the accumulator, $p\ge3$, so at least one new copy survives.
     >
     > On **$2\leftarrow3$**, the original gap at beat 1 appears at beats **1, 3, and 5**. The incoming 3 closes beat **3**. Beat **5** is a new gap that survives.
     >

4. For solo `ostinato-fold-left`, if the accumulator of period $L$ has $g \ge 1$ open gaps (`ComplexRest`) and a new prime $p \ge 3$ ($p \nmid L$) enters, tiling creates $(p - 1) \cdot g$ new gap copies (`gaps_created = (p - 1) · g`) while closing one phase per original gap (`gaps_filled = g`), giving strictly positive `net_gaps = (p - 2) · g > 0` and scaling the cycle's surviving open gaps from $g$ to $(p - 1) \cdot g = \phi(pL)$ (e.g. $2 \leftarrow 3$: $g = 1 \mapsto 2$ gaps at beats `1, 5`; $6 \leftarrow 5$: $g = 2 \mapsto 8$ gaps; $30 \leftarrow 7$: $g = 8 \mapsto 48$ gaps).

5. Combining Observation 2 (beat `1` is always unclosed, accounting for `1` of the $\phi(L)$ gaps) with Step 4, whenever $(p - 1) \cdot g \ge 2$ (which holds for every fold once $p \ge 3$ enters), at least one open gap $a > 1$ survives inside the folded cycle; any such minimal surviving gap $a \le \text{effective\_range}$ has no smaller prime divisor in the accumulator and is therefore a guaranteed `PrimeRest` (and observed prime) before the cutoff (e.g. beat `5` inside cutoff `10` on $2 \leftarrow 3$).

6. Similarly, by $\gcd(L - 1, L) = 1$ (since $L - (L - 1) = 1$), no factor $d \ge 2$ dividing the cycle period $L$ can divide $L - 1$. Hence beat $L - 1$ (i.e. $-1 \bmod L$, at 0-based index $L - 2$) lies in $(\mathbb{Z}/L\mathbb{Z})^\times$ and remains an unclosed `ComplexRest` under every fold—mirroring beat $1$ ($+1 \bmod L$)—while beat $L$ ($0 \bmod L$, at 0-based index $L - 1$) is always `Hit` at rotational identity.

7. Finally, having found certain gaps at beats 1 and l - 1; and that beat 1 is also l + 1 as in the infinitude (even after integrating our decompose-right function, and knowing that the dual encompasses all infinite natural numbers, and that we have imperfect coverage of those numbers, and that in future subdivisions we will duplicate beat l -1 <!-- ✂️ XXX deleted positional incorrectness ✂️ --> <!-- ✂️ transits to positions are prohibité, stay on dual my friend ✂️ -->, we can assemble a markov chain that extends infinitely and never exhausts the gaps; just makes them increasingly small. we have maintained discrete “line of sight” so to speak for the machine (with `obs7_next_prime_via_succ` and `obs7_next_prime_via_pred` supplying single primes outside `ps` via `Nat.minFac (L ± 1)`).

> **Translation:** Because beats $1 \equiv L + 1 \pmod L$ and $L - 1 \equiv -1 \pmod L$ remain in $(\mathbb{Z}/L\mathbb{Z})^\times$ across every fold—and `ostinato-decompose-right` introduces no new closures (`net_gaps = 0`)—each finite cycle $L_k = \prod_{i=1}^k p_i$ has strictly imperfect coverage $1 - \rho_k < 1$ with positive open transmittance $\rho_k = \frac{\phi(L_k)}{L_k} = \prod_{i=1}^k (1 - \frac{1}{p_i}) > 0$ on the dual $\mathbb{Z}/L_k\mathbb{Z}$. When a new prime $p_{k+1} \nmid L_k$ subdivides $L_k \mapsto p_{k+1} L_k$, each prior gap (including $L_k - 1$) duplicates into $p_{k+1}$ residues mod $p_{k+1}$: one residue is hit by $p_{k+1}$ while $p_{k+1} - 1 \ge 2$ remain open, so open gap density shrinks ($\rho_{k+1} < \rho_k$) while the abstract product `openGapCount` grows ($g_{k+1} = (p_{k+1}-1)g_k$). <!-- ✂️ XXX deleted positional incorrectness ✂️ --> <!-- ✂️ transits to positions are prohibité, stay on dual my friend ✂️ --> Meanwhile, any open beat $> 1$ within `effective_range` is certified prime (`solo_certifies_prime`), and Euclid's `Nat.minFac (L_k ± 1)` cannot share any prime factor with $L_k$ and is therefore prime, yielding an endless deterministic transition chain ($L_k \mapsto p_{k+1}L_k$) that maintains discrete line-of-sight without ever exhausting the gaps.

## Fold sequence

![Fold 6 ← 5](figures/fold-6-5.png)

![Fold 6 ← 5, re-represented](figures/fold-6-5-representation.png)

![Fold 30 ← 6](figures/fold-30-6.png)

![Fold 30 ← 7](figures/fold-30-7.png)

![Fold 210 ← 8](figures/fold-210-8.png)

## Second Run: C-Dialytika

To run the same frequency-space analysis on twin-prime centres $(t - 1, t + 1)$ using the C-Dialytika operator $\ddot c_n(t) = \dot c_n(t - 1)\,\dot c_n(t + 1)$, we replace the solo `beat` and `ostinato` definitions with centred C-Dialytika counterparts and drive them with a factor orchestrator.

### Definitions (Second Run)

16. define `beat-dialytika` (`Core.BeatDialytika`): a centred 4-state, 2-bit dipole (`0b00`..`0b11`) at centre $t$, constructed declaratively from `(primeBit, restBit)`:
    - `hit` (`0b00`): observed composite centre ($n \mid (t - 1)$ or $n \mid (t + 1)$ for some admitted factor $n > 1$, i.e. $t \equiv \pm 1 \pmod n$),
    - `complexRest` (`0b01`): open centre outside the certified effective range (raw torus gap before certification),
    - `twinPrimeNode` (`0b10`): certified twin-prime centre whose certificate is retained in `certifiedCentres` after a prime flank closes `restBit := 0` (`primeBit = 1`, `restBit = 0`),
    - `twinPrimeRest` (`0b11`): already-certified open twin-prime centre inside the effective range prior to encounter (`primeBit = 1`, `restBit = 1`).
    Under Definition 2 (`1` passes the prime test, and extending to integers accepts `0`), both `0` and `1` pass `IsModelPrime`, so under the declarative classifier `classifyTwinAt`, $t = 1$ (flanks `(0, 2)`) is `twinPrimeNode`, and $t = 2$ (flanks `(1, 3)`) is `twinPrimeRest` at $r = 2$ before becoming `twinPrimeNode` at $r = 3$; under the provenance classifier `classifyStateAt`, `t = 1` stays `hit` because `init` seeds `certifiedCentres` only with open (`restBit = true`) centres and `factor 2` already hits `t = 1`.
    Define the pure `beat-dialytika-fold` function taking two `beat-dialytika` states: it returns `complexRest` iff both rest bits are `1`, and `hit` otherwise.

17. define `ostinato-dialytika` (`Core.OstinatoDialytika`): a finite nonempty cycle of `beat-dialytika` paired with `largestFoldedRank`.
    - For harmonic factor $n > 1$, `ostinato-dialytika.factor n` places `hit` at beats $1$ and $n - 1$ ($t \equiv \pm 1 \pmod n$) and `complexRest` at every remaining beat (for $n = 2$, both flanks coincide at beat $1$, giving `[hit, complexRest]` with `gapCount = 1`; for $n \ge 3$, `hitCount = 2` and `gapCount = n - 2`).
    - Define `ostinato-dialytika-decompose-right` (`decomposeRightPair` / `decomposeRight`) and `ostinato-dialytika-fold-left` (`foldLeft`) over `BeatDialytika.fold`: `decomposeRightPair` finds the **first** common divisor `d` (`2 ≤ d < r`) of `l` and `r`, and **then** requires `1 < r / d`, both `factor d` and `factor (r / d)` to be covered by `object`, and `pureIncoming || object.covers incoming` (returning `none` without checking larger divisors if that smallest `d` fails), guaranteeing `foldLeft` preserves every beat of `object` whenever decomposition fires (`obs7_decomposeRight_preserves_object_beats`), while `foldLeft` tiles over `span = lcm(l, r_decomposed)` and compresses via `fromCycle`.

18. define `orchestrator` (`Core.Orchestrator`): tracks contiguous prime coverage via `contiguousThrough` and monotonically retained certificates via `certifiedCentres`, runs `runThrough` sequentially across integer ranks $n \ge 2$ (`3..through` from `factor 2`, `runThrough_succ`), classifies centres declaratively (`classifyTwinAt`) or purely from state provenance (`classifyStateAt`) with effective range $t + 1 < (r + 1)^2$ ($1 \le t \le (r + 1)^2 - 2$), proves separately via Euclid's `nextPrime r` and `composite_between_primes_inert` that intermediate composites $r < m < \text{nextPrime } r$ preserve all accumulator beats identically, overlaps any already-existing prime $p \in (r, (r + 1)^2 - 1)$ whose relevant factor range $2..\lfloor\sqrt{p+1}\rfloor$ lies in $2..r$ (`overlap_primes_inTwinEffectiveRange`), keeps every open beat in `inTwinEffectiveRange r` certified as `twinPrimeRest` before encounter while transitioning to `twinPrimeNode` when a prime flank closes it, and isolates the remaining open existence premise as `UnboundedOpenCentresInEffectiveRange` (`twin_primes_unbounded_of_open_centres`).

### Observations (Second Run: C-Dialytika)

1. **Dual surjectivity:** Every natural centre $t$ maps surjectively onto `Fin o.period` via $t \bmod L$.
2. **Beat $L$ always open:** For every factor $n > 1$, $n \nmid (n - 1)$ and $n \nmid (n + 1)$, so beat $n$ (`0 mod n`) is always `complexRest`, and `BeatDialytika.fold` preserves `complexRest` at beat $L$ across every fold.
3. **Two-lock CRT lifting:** When an odd prime $p \ge 3$ ($p \nmid L$) enters an accumulator of period $L$, each open centre $a \ge 1$ lifts to $p$ copies $a, a + L, \ldots, a + (p - 1)L$ hitting all $p$ residues mod $p$ bijectively:
   - One unique copy closes on the left flank ($a + k_L L \equiv +1 \pmod p$).
   - One unique copy closes on the right flank ($a + k_R L \equiv -1 \pmod p$).
   - Because $p \ge 3$ implies $+1 \not\equiv -1 \pmod p$, the two closures are distinct ($k_L \ne k_R$), leaving **exactly $p - 2$ surviving open centres** per prior gap (for $p = 3$, $1$ survives; for $p \ge 5$, at least $p - 2 \ge 3$ survive).
4. **Concrete sequence:** Matches the P-Dialytika fold counts: `2 ← 3` yields period `6`, stats `⟨3, 2, 2, 0⟩`, `1` open centre; `6 ← 4` decomposes by `2` with stats `⟨1, 0, 0, 0⟩`; `6 ← 5` yields period `30`, stats `⟨5, 4, 2, 2⟩`, `3` open centres.
5. **Twin-prime certificate & forward-look overlap:** On `2 ← 3` beat `6` (`(5, 7)`) survives open, and on `6 ← 5` beats `12` (`(11, 13)`), `18` (`(17, 19)`), and `30` (`(29, 31)`) survive open. In general, every centre $t \ge 1$ inside `inTwinEffectiveRange r` (`t + 1 < (r + 1)^2`) whose phase `restBit` remains open (`1`) at synced stage $r$ is already certified as `twinPrimeRest` before the head encounters $t - 1$, is retained permanently in `certifiedCentres`, and becomes `twinPrimeNode` when its prime flank closes `restBit` (as for centre `30` when factor `29` enters). Moreover, the forward effective range of stage $r$ encloses $2..\lfloor\sqrt{t+1}\rfloor \le r$ and overlaps the relevant factor range of every upcoming prime $p \in (r, (r + 1)^2 - 1)$, providing multiple valid prime transit paths.
6. **Boundary structure on $L$:** For every $d \ge 2$ dividing $L > 0$, $\gcd(L - 1, L) = \gcd(L + 1, L) = 1$, so beat $L$ (`0 mod L`) is always `complexRest`, whereas beats $1$ (`+1 mod L`) and $L - 1$ (`-1 mod L`) are always `hit`.
7. **Rational transmittance & survivor growth:** With `dialytikaShadow 2 = 1/2` and `dialytikaShadow q = 2/q` for $q \ge 3$, the full C-Dialytika transmittance over odd primes $qs$ is
   $$\rho_{\ddot c}(2 :: qs) = \frac{1}{2}\prod_{q \in qs}\left(1 - \frac{2}{q}\right) = \frac{\prod_{q \in qs}(q - 2)}{2 \prod_{q \in qs} q} > 0,$$
   so coverage $1 - \rho_{\ddot c} < 1$ is strictly imperfect at every finite prime stage, transmittance is strictly decreasing as odd primes enter, and the abstract product `openCentreCount` $\prod_{q \in qs}(q - 2)$ grows strictly whenever $q \ge 5$ (executable `gapCount` is checked concretely at `r = 2, 3, 5, 6`), while both flanks $L - 1$ and $L + 1$ at beat $L$ remain coprime to $L$ and supply separate prime divisors `Nat.minFac (L ± 1)` outside the stage (`obs7_coprime_flanks`) <!-- ✂️ XXX deleted positional incorrectness ✂️ --> <!-- ✂️ transits to positions are prohibité, stay on dual my friend ✂️ -->; proving that open centres land inside `inTwinEffectiveRange r` ($t + 1 < (r + 1)^2$) at unbounded stages `r` (`UnboundedOpenCentresInEffectiveRange`) remains **OPEN** (`twin_primes_unbounded_of_open_centres` is conditional on that premise).

