# Reproducing the Farey-gap computations

Run the commands from the directory containing the manuscript. The reference run used PowerShell 7.6.9, .NET 10, Python 3 and a C++20 compiler. The Python arithmetic uses integers and fractions from the standard library. Each order \(q\) in the middle check is the upper order in \(a(q)-a(q-1)\).

## Verify the analytic intervals

The three commands below verify the density table, the range from \(10^{10}\) to \(10^{12}\), and the two large ranges. They generate their own Farey partitions and round algebraic endpoints outwards. Each stops on a failed inequality.

~~~powershell
python -B check_middle_intervals.py
python -B check_slicing.py
python -B check_geometric_tail.py
~~~

Two independently written implementations check the finite partitions and the ten density thresholds. The second script also tests a sharper unconditional bound from 64 million, which overlaps the enumeration.

~~~powershell
python -B -X utf8 sources/复算切片证书.py
python -B -X utf8 sources/复算中段密度证书.py
~~~

## Regenerate the middle-range inputs

The input files contain little-endian triples of widths 4, 4 and 8 bytes, respectively \(q,\varphi(q),\sum_{j<q}\varphi(j)\). The first program uses a segmented prime sieve. The cross-check uses an odd-only linear sieve for all positive orders through 128 million. It verifies the record contents, end-of-file positions, the totient divisor-sum identity and the geometric hypotheses used by the half-strip criterion.

~~~powershell
New-Item -ItemType Directory -Force finite-middle | Out-Null
Add-Type -Path ./SelectOrders.cs -CompilerOptions '/optimize+'
[FareyOrderSelector]::Run((Resolve-Path ./finite-middle).Path)
g++ -std=c++20 -O3 sources/audit_middle_selection.cpp -o sources/audit_middle_selection.exe
./sources/audit_middle_selection.exe ./finite-middle
~~~

The expected list lengths in increasing order of the six bands are 775937, 977206, 1057787, 641713, 72272 and 150. The prefix sum at order 128000000 is 4980138851614140. [Independent full input check](sources/中段选阶逐项核验.tsv)

## Verify or regenerate the half-strip counts

The count at a selected order is the number of pairs with \(\lceil31q/100\rceil\le u\le\lfloor445q/1000\rfloor\), \(T\le uv<T+H\) and \((u,v)=1\). With the six inputs regenerated in the preceding section, the archived count streams can be checked directly in a fresh copy of this directory.

~~~powershell
Expand-Archive -LiteralPath ./farey-counts.zip -DestinationPath .
python -B audit_middle.py --final
python -B sources/audit_middle_chunks.py --require-complete
~~~

To recompute every half-count, start a separate copy with only freshly generated input files in its middle directory. The full scan takes 5,370,079,904,879 visits to smaller denominators across all orders. Each batch contains raw little-endian 32-bit half-counts and a JSON record with hashes of its input and output. The runner resumes its own completed batches. Timing fields record the duration of each run. The raw counting streams and the input and output digests can be compared across machines.

~~~powershell
pwsh -NoProfile -File ./run_middle.ps1 -Threads 6
python -B audit_middle.py --final
python -B sources/audit_middle_chunks.py --require-complete
~~~

The two audits check every recorded strict inequality and the coverage of all six bands. The second also uses ordinary division and Euclid's algorithm to recompute the half-strip count at a deterministic selection of orders, including boundary cases and the smallest surplus of each band. The source hashes are byte-sensitive. Preserve the supplied line endings for the C# source when comparing batch folders.

## Recompute the initial two million orders

Download the [OEIS b-file](https://oeis.org/A262669/b262669.txt) to provide the 5,001 reference values. Its SHA-256 for this run was `55536e509b5829462e0714f4873111f5ca606fd4daa68fa707b5a0968839cfd1`. Put new output in its own directory for comparison with the archived small-order result.

~~~powershell
New-Item -ItemType Directory -Force small-recheck | Out-Null
Invoke-WebRequest https://oeis.org/A262669/b262669.txt -OutFile ./small-recheck/b262669.txt
Add-Type -Path ./VerifyMonotonicity.cs -CompilerOptions '/optimize+'
$rows = (Resolve-Path ./small-recheck/b262669.txt).Path
$outputFile = Join-Path (Resolve-Path ./small-recheck).Path 'check-2000000.json'
[FareyCountVerifier]::Run(2000000,6,$rows,$outputFile)
python -B check_finite_samples.py ./small-recheck/check-2000000.json 2 5 60 100 182 246 1000 4999 5000 30000 100000 1000000 1500000 2000000
~~~

The raw increments occupy 7,999,996 bytes. Their expected SHA-256 is `c3609d41a4a69a63d45bf819113952cfbf9bc40910ebe7cc1c0a70fb0fb4814f`. The absolute count at two million is 403512460390. The fourteen-order check computes the count across the whole box from scratch with Möbius inversion. [Small-order report](check-2000000.json)

## Check the Lean supplement

Use the project's Lean 4.33.1 toolchain and its matching Mathlib checkout. From the manuscript directory, pass the path to the configured `formal-conjectures` checkout to the command below. The helper checks the SHA-256 of the bundled upstream statement and retrieves the four credited forward-neighbor lemmas from the original Left to Solve note. It compiles those inputs and the supplement in the local `.lean-check` directory. The upstream statement contains its registered proof hole. The five declarations printed from the supplement have only `propext`, `Classical.choice` and `Quot.sound` as axioms. [Upstream statement](sources/statement.lean) · [Waddlaw's public note](https://lefttosolve.com/api/desk/board?problem=oeis-a262669&since=935293) · [Supplement](CheckedBounds.lean)

~~~powershell
python -B verify_lean_supplement.py --project /path/to/formal-conjectures
~~~

The supplement includes the registered inequality `2*a(n)+e(n)≤c(n)` for all `n≥500000`. The interval table for `246≤n≤500000` has a separate full replay based on ordinary integer arithmetic. The replay starts from the interval endpoints and recomputes their summatory totients and full primitive-point counts. [Finite table](sources/size-intervals-246-500000.tsv) · [Integer replay](sources/replay_size_intervals.cpp) · [Replay result](sources/size-intervals-replay.log)

~~~powershell
g++ -std=c++20 -O3 sources/replay_size_intervals.cpp -o sources/replay_size_intervals.exe
./sources/replay_size_intervals.exe ./sources/size-intervals-246-500000.tsv
~~~
