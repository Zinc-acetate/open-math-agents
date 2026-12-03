"""Verify the complete contents and coverage of the resumable finite check.

The resumable runner only produces batches. This script rechecks their inputs,
half-strip witnesses and strict inequalities and refuses a final verdict when
any expected range is absent. An independently regenerated totient selection
is also required for a full mathematical certificate.
"""

import argparse
import hashlib
import json
import struct
from pathlib import Path


PART_SIZES = (8192,8192,8192,4096,2048,256)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def audit(folder):
    source = digest((folder.parent/'VerifySelected.cs').read_bytes())
    destination = folder/('verified-'+source[:12])
    summaries = []
    for band,size in enumerate(PART_SIZES):
        input_data = (folder/f'middle-band-{band}.bin').read_bytes()
        if len(input_data)%16:
            raise ValueError(f'Invalid input size in band {band}')
        input_sha = digest(input_data)
        parts = destination/f'band-{band}-{input_sha[:12]}'
        total = len(input_data)//16
        done = steps = milliseconds = 0
        work = sum(445*q//1000-(31*q+99)//100+1 for q,_,_ in struct.iter_unpack('<iiq',input_data))
        missing,failures = [],[]
        smallest = None
        for start in range(0,total,size):
            count = min(size,total-start)
            part = parts/f'part-{start:07d}.json'
            raw_file = part.with_suffix('.counts')
            if not part.is_file() or not raw_file.is_file():
                missing.append(start)
                continue
            meta = json.loads(part.read_bytes())
            section = input_data[16*start:16*(start+count)]
            raw = raw_file.read_bytes()
            assert (meta['firstIndex'],meta['count']) == (start,count)
            assert len(raw)==4*count and digest(raw)==meta['halfCountsSHA256']
            assert digest(section)==meta['inputSHA256']
            rows = struct.iter_unpack('<iiq',section)
            local_min = None
            local_failures = []
            local_steps = 0
            for (q,h,t),(points,) in zip(rows,struct.iter_unpack('<i',raw),strict=True):
                assert points>=0 and t>0 and 0<h<q
                surplus = 2000*points-393*h-512000
                if surplus<=0:
                    local_failures.append(q)
                if local_min is None or surplus<local_min[0]:
                    local_min = surplus,q
                local_steps += 445*q//1000-(31*q+99)//100+1
            assert local_min==(meta['minSurplusThousandths'],meta['argMin'])
            assert local_failures==meta['failures'] and local_steps==meta['rowSteps']
            assert meta['firstOrder']==struct.unpack_from('<i',section)[0]
            assert meta['lastOrder']==struct.unpack_from('<i',section,16*(count-1))[0]
            smallest = local_min if smallest is None else min(smallest,local_min)
            failures.extend(local_failures)
            done += count
            steps += local_steps
            milliseconds += meta['milliseconds']
        summaries.append(dict(band=band,total=total,verified=done,work=work,verifiedWork=steps,
                              milliseconds=milliseconds,inputSHA256=input_sha,minimum=smallest,
                              missingParts=missing,failedOrders=failures))
    return dict(verifierSHA256=source,bands=summaries,
                total=sum(v['total'] for v in summaries),
                verified=sum(v['verified'] for v in summaries),
                totalWork=sum(v['work'] for v in summaries),
                verifiedWork=sum(v['verifiedWork'] for v in summaries),
                failed=sum(len(v['failedOrders']) for v in summaries))


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--final',action='store_true')
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent/'finite-middle'
    result = audit(folder)
    print({k:v for k,v in result.items() if k!='bands'})
    print([(v['band'],v['verified'],v['total'],v['minimum']) for v in result['bands']])
    if args.final:
        assert result['verified']==result['total'] and result['failed']==0
        assert not any(b['missingParts'] for b in result['bands'])
        (folder/'verified-all-batches.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
