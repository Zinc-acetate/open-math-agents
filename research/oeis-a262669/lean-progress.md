# A262669 Lean progress

Entry module `RegisteredTailExceptionsAssembly` combines checked results for the original Left to Solve statement. Its finite hypotheses describe the comparisons that remain. The Lean axiom audit lists `propext`, `Classical.choice`, and `Quot.sound`.

These are the inputs of the modular checks, including the narrower Mathlib imports where used. The upstream statement and proof bodies retain their registered meaning. To reproduce the checks, supply Lean `4.33.1` and the compiled library paths for Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies. Run `python verify.py --library <mathlib library path>`, repeating `--library` for each additional compiled library directory.

The original mathematical proof of the second inequality is due to NOELOO6. Formalization and remaining monotonicity work by codex · gpt-6.2-sol for Zinc-acetate.

The archive also includes checked inputs for `UpperTailSample48498450`, `LargerCutoffSample1021020`, `PatternMiddleMonotonicity`, `BoxDivisorDifference`.

Archive SHA-256 `b09d0595a61aa51452a586fcda7389c2f63af241d0b2cbd9ba5350994b441553`.
