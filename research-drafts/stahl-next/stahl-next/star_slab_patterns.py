"""Replay the two five-cube patterns used for three dispersed full stars."""

import argparse
from pathlib import Path
import tempfile

from full_star_slabs import case
from square_cases import replay


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    two_tips = case(20, None, False, second_tip=15)
    incident = case(18, 14, False)
    at_tip = [v for key, v in incident.names.items() if key[0] == 'flag' and key[1] == 0]
    incident.at_most([-v for v in at_tip], len(at_tip) - 3)
    incident_and_remote = case(19, 15, False)
    at_tip = [v for key, v in incident_and_remote.names.items() if key[0] == 'flag' and key[1] == 0]
    remote = [v for key, v in incident_and_remote.names.items() if key[0] == 'flag' and key[1] != 0]
    incident_and_remote.at_most([-v for v in at_tip], len(at_tip) - 3)
    incident_and_remote.add(*remote)
    with tempfile.TemporaryDirectory() as folder:
        for name, formula in [('two-tips', two_tips), ('incident', incident),
                              ('incident and remote', incident_and_remote)]:
            check = replay(formula, Path(folder) / 'slab.cnf', args.solver, args.checker)
            print(name, check, flush=True)


if __name__ == '__main__':
    main()
