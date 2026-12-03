"""Read-only audit of published A262669 finite-middle chunks and Euclid spot checks."""

import argparse
import hashlib
import json
import random
import struct
import subprocess
from datetime import datetime, timezone
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SIZES = (8192, 8192, 8192, 4096, 2048, 256)
RECORD = struct.Struct('<iiq')
COUNT = struct.Struct('<i')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat(timespec='seconds')


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def check_integer_shortcuts():
    rng = random.Random(0x262669)
    ring, modulus = 1 << 32, 1 << 64
    divisors = (2, 3, 4, 59, 620_000, 1 << 21, 56_959_999, 56_960_000)
    divisors += tuple(rng.randrange(620_000, 56_960_001) for _ in range(256))
    quotients = rounded_high = 0
    for u in divisors:
        inverse = (modulus-1)//u + 1
        for v in (0, 1, 2_000_000, 127_999_999, rng.randrange(1, 128_000_000)):
            for remainder in (0, 1, u//2, u-2, u-1):
                a = v*u + remainder
                high = a*inverse >> 64
                rounded_high += high > a//u
                corrected = high - (high*u > a)
                check(corrected == a//u, 'incorrect reciprocal quotient')
                quotients += 1
    divisibility = 0
    for p in (3, 59, 61, 65_537, 56_959_997, ring-1,
              *(rng.randrange(27, 28_480_000)*2+1 for _ in range(256))):
        inv = p
        for _ in range(5):
            inv = inv*(2-p*inv) % ring
        check(inv == pow(p, -1, ring), 'incorrect modular inverse')
        threshold = (ring-1)//p
        last = p*threshold
        values = {0, 1, p-1, p, (p+1) % ring, last-1, last, (last+1) % ring,
                  ring-1, rng.randrange(ring), p*rng.randrange(threshold+1)}
        for v in values:
            check((v*inv % ring <= threshold) == (v % p == 0), 'bad divisibility shortcut')
            divisibility += 1
    check(0 < rounded_high < quotients, 'quotient witnesses missed a branch')
    return dict(quotientCases=quotients, correctedHighEstimates=rounded_high,
                divisibilityCases=divisibility)


def read_band(band, input_data, digest, files, sample_limit):
    part_size = SIZES[band]
    total = len(input_data) // RECORD.size
    expected = set(range(0, total, part_size))
    sizes = [min(part_size, total-start) for start, _ in files]
    done = sum(sizes)
    rng = random.Random(262669 + band)
    positions = set(rng.sample(range(done), min(sample_limit, done)))
    if done:
        positions.update((0, done-1))
    selected = {}
    minimum = None
    tightest = None
    bad = []
    walked = 0
    aggregate_inputs = hashlib.sha256()
    aggregate_counts = hashlib.sha256()
    for start, path in files:
        check(start in expected, f'unexpected or duplicate part {path}')
        expected.remove(start)
        count = min(part_size, total - start)
        report = json.loads(path.read_bytes())
        raw = path.with_suffix('.counts').read_bytes()
        chunk = memoryview(input_data)[start*RECORD.size:(start+count)*RECORD.size]
        check(len(raw) == COUNT.size*count, f'bad counts length {path}')
        aggregate_inputs.update(chunk)
        aggregate_counts.update(raw)
        mini = None
        failures = []
        steps = 0
        first = last = None
        for i, ((n, h, t), (value,)) in enumerate(zip(RECORD.iter_unpack(chunk), COUNT.iter_unpack(raw))):
            lo, hi = (31*n+99)//100, 445*n//1000
            check(0 <= value <= 2*(hi-lo+1), f'impossible counts value at {n}')
            check(hi**2 < t and t+h < (n-1)*lo, f'invalid half-strip at {n}')
            surplus = 2000*value - 393*h - 512000
            row = (n, h, t, value)
            if walked+i in positions:
                selected[n] = row
            if mini is None or (surplus, n) < mini:
                mini = surplus, n
            if minimum is None or (surplus, n) < minimum:
                minimum, tightest = (surplus, n), row
            if surplus <= 0:
                failures.append(n)
            steps += hi-lo+1
            if i == 0:
                first = n
            last = n
        values = dict(firstIndex=start, count=count, firstOrder=first, lastOrder=last,
                      rowSteps=steps, minSurplusThousandths=mini[0], argMin=mini[1],
                      failures=failures, inputSHA256=sha(chunk), halfCountsSHA256=sha(raw))
        for key, value in values.items():
            check(value == report.get(key), f'{path.name} {key} mismatch')
        walked += count
        bad.extend(failures)
    if tightest:
        selected[tightest[0]] = tightest
    summary = dict(band=band, inputSHA256=digest, inputOrders=total,
                   verifiedParts=len(files), expectedParts=len(files)+len(expected),
                   checkedOrders=done, missingParts=len(expected),
                   firstMissingIndex=min(expected, default=None),
                   minSurplusThousandths=minimum[0] if minimum else None,
                   argMin=minimum[1] if minimum else None, failures=bad,
                   checkedInputStreamSHA256=aggregate_inputs.hexdigest(),
                   checkedHalfCountsStreamSHA256=aggregate_counts.hexdigest())
    return summary, selected


def audit(executable, sample_limit):
    root = ROOT / 'finite-middle'
    source = sha((ROOT / 'VerifySelected.cs').read_bytes())
    dest = root / ('verified-' + source[:12])
    snapshot = dict(startedUTC=now(), verifierSHA256=source,
                    selectorSHA256=sha((ROOT / 'SelectOrders.cs').read_bytes()),
                    runnerSHA256=sha((ROOT / 'run_middle.ps1').read_bytes()))
    snapshot['integerShortcuts'] = check_integer_shortcuts()
    snapshots = []
    for band in range(6):
        input_data = (root / f'middle-band-{band}.bin').read_bytes()
        check(len(input_data) % RECORD.size == 0, 'truncated input')
        digest = sha(input_data)
        folder = dest / f'band-{band}-{digest[:12]}'
        files = sorted((int(p.stem[5:]), p) for p in folder.glob('part-*.json'))
        snapshots.append((input_data, digest, files))
    snapshot['listingCompletedUTC'] = now()
    bands, sampled = [], {}
    for band, data in enumerate(snapshots):
        result, samples = read_band(band, *data, sample_limit)
        bands.append(result)
        sampled.update(samples)
    ordered = sorted(sampled.values())
    batch = ''.join(f'{n} {h} {t}\n' for n, h, t, _ in ordered)
    direct = subprocess.run([str(executable.resolve()), '--points'], input=batch,
                            text=True, capture_output=True, check=True)
    pairs = [tuple(map(int, row.split())) for row in direct.stdout.splitlines()]
    check(pairs == [(n, v) for n, _, _, v in ordered], 'ordinary Euclid sample mismatch')
    snapshot.update(bands=bands, checkedOrders=sum(b['checkedOrders'] for b in bands),
                    expectedOrders=sum(b['inputOrders'] for b in bands),
                    complete=all(b['missingParts'] == 0 for b in bands),
                    failures=sum((b['failures'] for b in bands), []),
                    euclidChecks=[dict(n=n, phi=h, previousTotientSum=t, halfCount=v)
                                  for n, h, t, v in ordered], finishedUTC=now())
    return snapshot


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exe', type=Path, default=HERE / 'audit_middle_selection.exe')
    parser.add_argument('--samples', type=int, default=12,
                        help='seeded random samples per band in addition to boundary and minimum cases')
    parser.add_argument('--out', type=Path)
    parser.add_argument('--require-complete', action='store_true')
    args = parser.parse_args()
    check(args.samples > 0, 'request at least one random sample')
    result = audit(args.exe, args.samples)
    rendered = json.dumps(result, ensure_ascii=False, indent=2)
    if args.out:
        args.out.write_text(rendered+'\n', encoding='utf-8')
    else:
        print(rendered)
    print(result['checkedOrders'], '/', result['expectedOrders'], 'orders;', len(result['euclidChecks']),
          'ordinary Euclid samples; completed', result['complete'], 'failures', len(result['failures']))
    if result['failures'] or (args.require_complete and not result['complete']):
        raise SystemExit(1)
