"""Optional. Read four pinned MATLAB files locally and extract integer peak indices."""
from pathlib import Path
import hashlib
import json
import sys

HASHES = {
    "0.0": "d944089e3c872b27dc9dcbf9112978b7fa170c483c3b240a8a3d62a3293c994a",
    "2.5": "7e627b834ce8d8265dbd3f0b6f11adaa9aa646479b9679c9fdea4a4bebcd8f0c",
    "5.0": "0055eaa2b9902818fd2465f44078db2f5e9580d86ee3f72af1be8c1be1e5c9b7",
    "15.0": "6f17757e040ee929f21609709a827c3931ee86f46cfd75f2079d79412fd73a56",
}


def extract(folder, end=240):
    import numpy as np
    from scipy.io import loadmat
    from io import BytesIO
    out = {}
    for angle, expected in HASHES.items():
        raw = (folder / f"angle_{angle}.mat").read_bytes()
        if hashlib.sha256(raw).hexdigest() != expected:
            raise ValueError("Unexpected file for " + angle)
        a = loadmat(BytesIO(raw))["brir"]
        if a.shape != (65536, 2, 24) or not np.isfinite(a).all():
            raise ValueError("Unexpected data")
        out[angle] = {}
        for ch in range(1, 25):
            if ch in (4, 10):
                continue
            v = []
            for ear in (0, 1):
                x = np.abs(a[:, ear, ch - 1])
                p = int(x[:4096].argmax())
                q = p + 48 + int(x[p + 48:p + end + 1].argmax())
                v += [p, q]
            out[angle][str(ch)] = v
    return out


if __name__ == "__main__":
    data = extract(Path(sys.argv[1]))
    print(json.dumps(data, indent=1))
