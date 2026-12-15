# Twin Primes Pseudocode

<!-- ✂️ transits to positions are prohibité, stay on dual my friend ✂️ -->

### Complete Structural View of the Proof

```text
TwinPrimeMarkov (Core/TwinPrimeMarkov.lean)
  init:
    currentT = 1
    supply   = 1
    tracker  = Beat.complexRest (0b01)

  loop (from MarkovState):
    (scan, f1, f2) = advance state          [t' = currentT + 1; rotates each factor n by 1/n]
      | composite     -> (⟨F, F⟩, 0,   0)   [inert]
      | prime n = 2   -> (⟨T, F⟩, 1/2, 0)   [single scanline]
      | prime n >= 3  -> (⟨T, T⟩, 1/n, 2/n) [both scanlines]
    deg            = degenerate scan        [collapses (T, F) and (F, T) -> either]
      | (false, false) -> neither (0b00)
      | (true,  false) -> either  (0b10)
      | (false, true)  -> either  (0b10)
      | (true,  true)  -> both    (0b11)
    state'         = evaluate state scan f1 f2
      | neither -> remain same
          currentT' = currentT + 1
          supply'   = supply
          tracker'  = tracker
      | either  -> single-scanline fractional reduction
          currentT' = currentT + 1
          supply'   = (1 - f1) * supply     [> 0 since f1 in [0, 1)]
          tracker'  = rotateBeat tracker
      | both    -> double-scanline fractional reduction
          currentT' = currentT + 1
          supply'   = (1 - f2) * supply     [> 0 since f2 in [0, 1)]
          tracker'  = rotateBeat (rotateBeat tracker)
    return -> state'                        [markov_loop_never_exhausts: ∀ n, 0 < supply]
```

### Markhov Chain in Graphic Form

```mermaid
flowchart LR
    Init["init: T = 1, supply = 1, tracker = complexRest (0b01)"] --> T["Source Node: MarkovState (currentT, supply, tracker)"]
    T -- "advance: n = T + 1, rotate by 1/n" --> Scan["2D ScanDipole: (left, right) in BitVec 2"]
    Scan -- "degenerate left/right" --> Eval{"DegenerateHit: neither / either / both"}
    Eval -- "neither (0b00)" --> Same["Remain Same: supply unchanged, tracker unchanged"]
    Eval -- "either (0b10, f1 in [0, 1))" --> One["Reduce 1x: supply' = (1 - f1) * supply > 0, rotateBeat"]
    Eval -- "both (0b11, f2 in [0, 1))" --> Two["Reduce 2x: supply' = (1 - f2) * supply > 0, rotateBeat^2"]
    Same --> T
    One --> T
    Two --> T
```
