# Signatures of direct and reflected arrivals

Section 6 of the [source-count paper](../../preprints/acoustic-catalogues/paper.pdf) asks which uniform parameter grids preserve the complete list of masks available at each site. The list includes alternatives that cannot participate in a full cover.

From this directory run the following command with Python 3.11 or later.

~~~sh
python3 -IB check.py
~~~

The output must match [expected.json](expected.json). The program uses the standard library and the [catalogue checker](../acoustic-catalogues/check.py) in this repository.

## Reconstructing a signature

Receiver zero has centres 30, 33, 36 and 39. Receiver one has centres one unit earlier. Both radii are one. The sites are 2 through 6, the doubled reflector coordinate ranges from 15 to 20, and the clock offset ranges from −2 to 2. At a grid point multiply all times by the denominator. Enumerate the direct times at receiver zero that also meet a window at the other receiver. Test whether adding the echo delay yields another such time. All interval endpoints after scaling are integers, so a valid assignment can always use one of these times.

Labels 0 through 3 at receiver zero use bits 0 through 3. Receiver one uses bits 4 through 7. A site may be omitted or use one mask. A cover has all eight bits set. A separate calculation checks every grid point with even denominator 2, 4, 6 or 8 by pairing events with the catalogue checker. To keep receiver separation one after rescaling by a factor f, replace each second-receiver centre b by f(b+1)−1.

The half grid records 68 signatures, including 33 admitting a cover. The quarter grid records 98, including 46 admitting a cover. At W = 75/4 and c = −3/2 only site 5 is admissible, with mask 153. On the half grid, site 6 always has an available mask when site 5 offers mask 153. Missing a signature need not lose any source count. The paper proves why one grid suffices for counts and another for all signatures.
