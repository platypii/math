# Math

## The Berkowitz–Devlin conjecture on large permanents

[Hexagon 2612.12154v1](https://hexagonmath.org/2612.12154v1) · [PDF](papers/large-permanents/permanent.pdf) · [LaTeX](papers/large-permanents/main.tex) · [Lean proof](papers/large-permanents/anc/Minors.lean)

If a complex contraction has permanent of modulus at least one half, at most 34 rows can have every entry of modulus at most 0.9, regardless of the matrix size.

To build the paper, run `latexmk -pdf main.tex` in `papers/large-permanents`.
To check the proof, run `lake build` in its `anc` directory.
