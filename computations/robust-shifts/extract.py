"""Optional local re-extraction from the pinned source revisions in README.md."""
import csv
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

import numpy as np
from scipy.io import loadmat

from ctypes import POINTER, CDLL,c_int,c_size_t,c_double,byref
from ctypes.util import find_library
lib=CDLL(find_library("netcdf"))
def ok(k):
 if k!=0:raise ValueError(k)
def load(filename,names):
 out={}
 f=c_int()
 ok(lib.nc_open(str(filename).encode(),0,byref(f)))
 try:
  for name in names:
   k=c_int()
   ok(lib.nc_inq_varid(f,name.encode(),byref(k)))
   n=c_int()
   ok(lib.nc_inq_varndims(f,k,byref(n)))
   if not 0<=n.value<=6:raise ValueError('shape')
   dims=(c_int*n.value)()
   ok(lib.nc_inq_vardimid(f,k,dims))
   shape=[]
   for dim in dims:
    a=c_size_t()
    ok(lib.nc_inq_dimlen(f,dim,byref(a)))
    shape.append(a.value)
   data=np.empty(shape,dtype=np.float64)
   ok(lib.nc_get_var_double(f,k,data.ctypes.data_as(POINTER(c_double))))
   out[name]=data
 finally:ok(lib.nc_close(f))
 return out

HASHES = {
    "UniS_Room_A_BRIR_48k.sofa": "b956556239b79a47961ad0d2dac39147eaf2081abb530162b16eb186bae36547",
    "UniS_Room_B_BRIR_48k.sofa": "f42eea9f6043dd887e02596ff201879886d67f403f4946b7bf72bdb1fec079f4",
    "UniS_Room_C_BRIR_48k.sofa": "a8c6787a09d84ef7eb3071a9d26d50fd29b53326f320165ef9c30c2fbfee8c59",
    "UniS_Room_D_BRIR_48k.sofa": "51f3791957a5ded4cfaca730f42e9a3d9a72441e3641147b5d896e0b41e855f8",
    "angle_0.0.mat": "d944089e3c872b27dc9dcbf9112978b7fa170c483c3b240a8a3d62a3293c994a",
    "angle_15.0.mat": "6f17757e040ee929f21609709a827c3931ee86f46cfd75f2079d79412fd73a56",
    "angle_2.5.mat": "7e627b834ce8d8265dbd3f0b6f11adaa9aa646479b9679c9fdea4a4bebcd8f0c",
    "angle_5.0.mat": "0055eaa2b9902818fd2465f44078db2f5e9580d86ee3f72af1be8c1be1e5c9b7",
    "echo_pickpeaking.csv": "f1c3a6b9ea46914857ef77cc4f3953582071d67ab0a29adcb499287d35b010ce",
}


def features(x):
    # Sort ranks in increasing amplitude. Earlier peaks win ties.
    p = int(x[:4096].argmax())
    a = x[p+48:p+242]
    u = sorted(range(194), key=lambda j: (a[j], -j))
    code = bytearray(194)
    for k,i in enumerate(u):
        code[i] = k
    return p, code.hex()


def extract(folder):
    for name,digest in HASHES.items():
        if hashlib.sha256((folder/name).read_bytes()).hexdigest() != digest:
            raise ValueError(name)
    output = {}
    for name in HASHES:
        if name.endswith(".csv"):
            continue
        if name.endswith(".sofa"):
            d = load(folder/name, ["Data.IR", "Data.SamplingRate", "Data.Delay", "SourcePosition"])
            series = d["Data.IR"]
            label = name.split("_")[2]
            if (series.shape[:2] != (37,2) or list(d["Data.SamplingRate"]) != [48000]
                    or d["Data.Delay"].any()):
                raise ValueError(name)
        else:
            raw = loadmat(folder/name)["brir"]
            if raw.shape != (65536, 2, 24):
                raise ValueError(name)
            series = np.delete(raw, [3,9], axis=2).transpose(2,1,0)
            label = "listening_" + name[6:-4]
        if not np.isfinite(series).all():
            raise ValueError(name)
        result = []
        for left,right in np.abs(series):
            p,u = features(left)
            q,v = features(right)
            result.append([q-p,u,v])
        output[label] = result

    labels = ["direct","ceiling","floor","west","south","east","north"]
    records = {}
    with (folder/"echo_pickpeaking.csv").open(encoding="utf8") as src:
        for row in csv.DictReader(src):
            i,j,a = [int(Fraction(row[k])) for k in ("mic","src","arr")]
            if (i,j) in records or i//5 != a:
                raise ValueError("unexpected array index")
            records[i,j] = [Fraction(row[k]) for k in labels]
    if len(records) != 120:
        raise ValueError("unexpected label count")
    # One adjacent microphone pair within an array, one source.
    output["labels"] = [[round((b-a)*48000) for a,b in zip(records[i,j],records[i+1,j])]
                        for i in range(30) if i%5 < 4 for j in range(4)]
    return output


if __name__ == "__main__":
    print(json.dumps(extract(Path(sys.argv[1])),indent=1,sort_keys=True))
