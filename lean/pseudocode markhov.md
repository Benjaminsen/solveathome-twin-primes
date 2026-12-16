# Twin Primes Pseudocode

<!-- ✂️ transits to positions are prohibité, stay on dual my friend ✂️ -->

### Complete Structural View of the Proof

```text
TwinPrimeMarkov (Core/TwinPrimeMarkov.lean)
  init:
    currentT = 1
    supply   = 1
    tracker  = BeatDialytika.complexRest (0b01)

  loop (from MarkovState):
    (stepBeat, f) = advance state           [n = currentT + 1; factorPhase_succ rotates by 1/n]
      | composite     -> (complexRest, 0)   [inert]
      | prime n = 2   -> (hit, 1/2)
      | prime n >= 3  -> (hit, 2/n)
    <!-- ✂️ deleted ScanDipole / DegenerateHit (2-bit BeatDialytika only) ✂️ -->
    state' = evaluate state stepBeat f
      | restBit = true  -> remain same
          currentT' = currentT + 1
          supply'   = supply
          tracker'  = tracker
      | restBit = false -> hit fractional reduction
          currentT' = currentT + 1
          supply'   = (1 - f) * supply      [> 0 since f in [0, 1)]
          tracker'  = BeatDialytika.fold_twin tracker stepBeat
    return -> state'                        [markov_loop_never_exhausts: ∀ n, 0 < supply; twinBit stays false]
```

### Markhov Chain in Graphic Form

```mermaid
flowchart LR
    Init["init: T = 1, supply = 1, tracker = BeatDialytika.complexRest (0b01)"] --> T["Source Node: MarkovState (currentT, supply, tracker)"]
    T -- "advance: n = T + 1, rotate by 1/n" --> Eval{"evaluate: 2-bit BeatDialytika (restBit)"}
    Eval -- "complexRest (restBit = 1, f = 0)" --> Same["Remain Same: supply unchanged, tracker unchanged"]
    Eval -- "hit (restBit = 0, f in [0, 1))" --> Hit["Reduce Fraction: supply' = (1 - f) * supply > 0, BeatDialytika.fold_twin"]
    Same --> T
    Hit --> T
```
