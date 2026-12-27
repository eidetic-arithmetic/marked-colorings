# Exact transport of the largest three-mark certificate

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

The private proof fixture `research/marked-coloring-costs/stahl-next/local-certificates/three-fourteen-43.txt.xz` at Math `731d6799238ce9200c9ef36699f79dbd593d4e6e` is an ordinary 14,009,448-byte xz file (Git blob `2e8ebd899c84567db3a7cb64966861290be205d6`; SHA-256 `370e282c02c49196fc05193d7ec25af1412d73fb7f1b23e2ed302fe7010bf518`). It has been split strictly by byte offset into these two public files to fit the transfer limit:

| Path relative to this draft | Byte range (half-open) | Git blob | SHA-256 |
|---|---|---|---|
| `stahl-next/local-certificates/three-fourteen-43.txt.xz.part00` | 0–7,500,000 | `d62942bb8396136c4f96c60780fd3e61b5288d4a` | `14aa5cff562b3b6ec8b36cdd9a80869314cf79d7d0ae5afe3c6c9388cd3529da` |
| `stahl-next/local-certificates/three-fourteen-43.txt.xz.part01` | 7,500,000–14,009,448 | `47b7802fc3cca9afc951ca0f711ec54cf6ba47a9` | `f856f7502316e37e7d5c7d6879844a208471b605e5b9dbe95e0bd903a48dde93` |

The parts are derived transport artifacts, not separate private source blobs. No recompression or changes to the proof/checker were made. After checking the public manifest, reassemble from this draft directory:

```sh
cd stahl-next/local-certificates
cat three-fourteen-43.txt.xz.part00 three-fourteen-43.txt.xz.part01 > three-fourteen-43.txt.xz
printf '%s  %s\n' 370e282c02c49196fc05193d7ec25af1412d73fb7f1b23e2ed302fe7010bf518 three-fourteen-43.txt.xz | sha256sum -c -
git hash-object three-fourteen-43.txt.xz # 2e8ebd899c84567db3a7cb64966861290be205d6
```

The original proof checker `three_fourteen.py` reads the reassembled filename. The other four three-mark certificates and all four two-mark certificates are included intact. The previously missing two-mark case 4 is an exact source blob, not split.
