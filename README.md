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

## Documentation

- [Repository design](docs/point-calculation-repository-design.md): scope,
  evaluation and settlement boundaries, and implementation status.
- [Glossary](docs/glossary.md): scoring terminology and definitions.
