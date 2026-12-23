"""Replay the archived mathematics certificates; no SAT solver is required."""
from pathlib import Path
import json
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    scripts = [
        'verify_stahl_four.py',
        'verify_robust.py',
        'verify_pair_loss.py',
        'verify_pair_hole.py',
        'verify_two_mark_pair_loss.py',
        'verify_two_pair_loss.py',
        'verify_four_families.py',
        'verify_n12_e3.py',
        'verify_robust_all_weights.py',
        'verify_dual_limits.py',
        'verify_matching.py',
        'verify_pair_prices.py',
        'verify_marked_pairs.py',
        'verify_core.py',
        'verify_frontier.py',
    ]
    receipts = []
    for script in scripts:
        result = subprocess.run([sys.executable, str(root / script)],
                                cwd=root, capture_output=True, text=True,
                                timeout=300, check=False)
        receipt = dict(script=script, returncode=result.returncode,
                       stdout=result.stdout, stderr=result.stderr)
        receipts.append(receipt)
        print(('PASS ' if result.returncode == 0 else 'FAIL ') + script,
              flush=True)
        if result.returncode:
            print(result.stdout, end='')
            print(result.stderr, end='', file=sys.stderr)
            raise SystemExit(result.returncode)
    result = dict(status='all certificate replays passed',
                  mathematical_dependencies='The written arguments and cited '
                  'classification and chromatic theorems remain proof inputs; '
                  'these scripts verify the finite encodings and calculations.',
                  scripts=receipts)
    (root / 'verification-receipt.json').write_text(
        json.dumps(result, indent=2) + '\n')
    print(f'All {len(scripts)} components passed. Receipt: verification-receipt.json')


if __name__ == '__main__':
    main()
