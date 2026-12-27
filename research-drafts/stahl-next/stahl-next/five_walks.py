"""Finish the five-coordinate case with the integer checker of Three-Axes.md."""
from pathlib import Path
from axis_walks import check_file


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    words = Path(__file__).with_name('five_remaining.txt').read_text().splitlines()
    assert len(words) == len(set(words)) == 23
    assert check_file('five_walks.txt') == set(words)
    print("All 23 comparisons exceed 89.")
