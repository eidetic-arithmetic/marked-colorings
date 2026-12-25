"""Replay the ten-unit case. Run from stahl-next with assertions enabled."""
from pathlib import Path
from check28 import margin
from five import caps
from ten_ceiling import verify

def check():
    if not __debug__:
        raise RuntimeError("Assertions required")
    verify()
    start = 0
    for line in Path(__file__).with_name("ten27.txt").read_text().splitlines():
        lo, hi, *row = map(int, line.split())
        assert lo == start and lo <= hi <= 140
        gap = margin(27, caps, 10, 0, 0, 5, 0, 280, lo, hi, tuple(row), 0)
        assert gap > 0
        print(lo, hi, gap, "with one more HM", gap-row[9])
        start = hi+1
    assert start == 141

if __name__ == "__main__":
    check()
