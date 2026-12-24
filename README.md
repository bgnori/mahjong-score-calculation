# Mahjong Score Calculation

An independent Lean 4 consumer of `mahjong-domain-core` for evaluating winning
hands and calculating point movements under explicit scoring rules. The initial
implementation targets common four-player Japanese riichi rules; it does not
cover every venue or tournament variation.

The public Lean namespace and root module are `MahjongScore`. The package uses
the version pinned in [`lean-toolchain`](lean-toolchain) and requires a sibling
checkout of `mahjong-domain-core`.

## Repository layout

```text
.
├── MahjongScore.lean       # Public library entry point
├── MahjongScore/           # Scoring and settlement modules
├── MahjongScoreTests.lean  # Regression test entry point
├── MahjongScoreTests/      # Explicitly-built regression tests
└── docs/                   # Design, terminology, and repository notes
```

## Build and test

Run these commands from the repository root:

```sh
lake build
lake build MahjongScoreTests
```

The default build compiles `MahjongScore`. The test library is built explicitly.
Lake resolves the shared domain from `../mahjong-domain-core`.

## Final placement

`MahjongScore.rankByScoreFromInitialDealer` orders the four players from first
to fourth by descending `Score`. For ties, it uses East 1 wind order starting
at the supplied initial dealer, following `PlayerId.all` cyclically. Use it
only when the rules select this tie-break (for example,
[Tenhou four-player rules](https://tenhou.net/man/#RULE)). It does not award
unclaimed kyotaku, decide when a match ends, or calculate settlement `Pt`.

## Settlement CLI

Lean consumers can call `MahjongScore.settleObservedWin` directly for one
accepted win. The caller resolves multi-ron priority before supplying honba
and kyotaku. `lake build mahjong-settle` builds a JSON command-line interface
over the same calculation for non-Lean consumers.
It reads `{"requests": [...]}` from stdin and prints `{"results": [...]}`.
Each request carries observed scoring inputs (`fu`, `han`, `yakuman_units`,
`method`, `winner_seat`, `discarder_seat`, `dealer_seat`, `honba`,
`kyotaku_point_balance`); each result returns the capped `base_value` from
`resolveHandLimit` under `commonYonmaRules` and the `delta_a`/`delta_b`/
`delta_c` five-component vectors (four players plus kyotaku) from
`calculateDeltaA/B/C` with the Tenhou/Jantama yonma kyotaku and honba rows.
Multi-ron priority is resolved by the caller: a non-priority winner is sent
with zero honba and a zero kyotaku balance. Invalid input fails the process;
it never substitutes defaults.

## Documentation

- [Repository design](docs/point-calculation-repository-design.md): scope,
  evaluation and settlement boundaries, and implementation status.
- [Glossary](docs/glossary.md): scoring terminology and definitions.
