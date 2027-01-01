"""8K figures (7680 x 4320) for the write-up. Usage: python3 scripts/figures.py [name ...]

  bound      the 49/48 bound: constants, volume bound and trial areas (from benchmarks/*.json)
  lensing    geodesics of the time-symmetric slice of two black holes, traced per pixel
  ricci      line integral convolution along an eigenvector field of the Ricci tensor
  solids     trial least-area surfaces of Platonic clusters, deformation exaggerated
Full size goes to docs/figures/*.jpg, 1600-pixel previews to docs/figures/preview/.
"""
import ctypes
import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from PIL import Image

W, H = 7680, 4320
OUT = "docs/figures"
F = ctypes.POINTER(ctypes.c_float)
ptr = lambda a: a.ctypes.data_as(F)
lerp = lambda t, stops: np.stack([np.interp(t, np.linspace(0, 1, len(stops)), [int(s[i:i + 2], 16) / 255 for s in stops])
                                  for i in (0, 2, 4)], -1).astype(np.float32)


def kernels():
    lib = os.path.join(tempfile.mkdtemp(), "k.so")
    subprocess.run(["cc", "-O3", "-ffast-math", "-shared", "-fPIC", "scripts/atg_render.c", "-o", lib, "-lm"], check=True)
    return ctypes.CDLL(lib)


def save(img, name):
    os.makedirs(OUT + "/preview", exist_ok=True)
    im = img if isinstance(img, Image.Image) else Image.fromarray(img)
    assert im.size == (W, H), im.size
    im.save(f"{OUT}/{name}.jpg", quality=86, subsampling=0)
    im.resize((1600, 900), Image.LANCZOS).save(f"{OUT}/preview/{name}.jpg", quality=88)
    print("wrote", name, os.path.getsize(f"{OUT}/{name}.jpg") // 2**20, "MB", flush=True)


def strips(fn, n=48):
    """Fill an 8K image strip by strip on a few threads; the C kernels release the GIL."""
    img = np.empty((H, W, 3), np.uint8); e = np.linspace(0, H, n + 1).astype(int)

    def job(k):
        img[e[k]:e[k + 1]] = (np.clip(fn(e[k], e[k + 1]), 0, 1) * 255 + .5).astype(np.uint8)
    with ThreadPoolExecutor(6) as ex:
        list(ex.map(job, range(n)))
    return img


def sky(v, kind):
    """Colour of direction v: kind 0 is our end, 1 and 2 are the ends behind the holes."""
    x, y, z = v[..., 0], v[..., 1], v[..., 2]
    q = np.sin(3.1 * x + 2 * np.sin(2.3 * y + kind)) + np.sin(4.3 * y + 1.7 * np.sin(3.7 * z + 2 * x))
    q = q + .6 * np.sin(9 * z + 3 * np.sin(5 * x + 4 * y)) + .3 * np.sin(23 * x + 17 * y + 4 * q)
    c = lerp(np.clip(.5 + .19 * q, 0, 1), (["05061a", "14206b", "3a3fd0", "b044d8", "ff8ac2"],
             ["1a0500", "7a1c00", "f05a12", "ffb02e", "fff2b0"],
             ["00140f", "005a4a", "00b894", "5ff0c0", "f0ffe0"])[kind])
    if kind == 0:
        s = v * 70; cell = np.floor(s); f = s - cell - .5
        h = np.sin(cell @ np.array([12.9898, 78.233, 37.719], np.float32)) * 43758.55; h -= np.floor(h)
        c += (np.exp(-(f**2).sum(-1) * 90) * (h > .9) * (h - .88) * 16)[..., None]
    else:
        lat = np.arcsin(np.clip(y, -1, 1)) * 12 / np.pi; lon = np.arctan2(z, x) * 12 / np.pi
        near = np.minimum(abs(lat - np.round(lat)), abs(lon - np.round(lon)) * np.sqrt(1 - np.clip(y * y, 0, 1)))
        c = c + .55 * np.exp(-(near / .035)**2)[..., None]
    return c


def lensing(b=1.1, eye=9.0, fov=.52):
    k = kernels(); c = np.array([0, 0, -b, 0, 0, b], np.float32); a = np.array([.5, .5], np.float32)
    e = np.array([-eye, 0, 0], np.float32); zz = ((np.arange(W) + .5) / W * 2 - 1) * fov * W / H

    def strip(y0, y1):
        # the scene is symmetric under z -> -z, so trace half of every row
        h = W // 2; yy = -((np.arange(y0, y1) + .5) / H * 2 - 1) * fov
        d = np.stack(np.broadcast_arrays(1., yy[:, None], zz[None, h:]), -1).astype(np.float32).reshape(-1, 3)
        d = np.ascontiguousarray(d / np.linalg.norm(d, axis=1, keepdims=True)); o = np.empty((len(d), 4), np.float32)
        k.trace(len(d), ptr(d), ptr(e), 2, ptr(c), ptr(a), ptr(o))
        o = o.reshape(y1 - y0, h, 4); m = o[:, ::-1].copy(); m[..., 2] *= -1
        m[..., 3] = np.choose(m[..., 3].astype(int), [0, 2, 1]); o = np.concatenate([m, o], 1)
        img = np.zeros(o.shape[:2] + (3,), np.float32)
        for j in range(3):
            s = o[..., 3] == j
            img[s] = sky(o[s][:, :3], j)
        return img
    save(strips(strip), "two_holes_geodesics")


def ricci(b=.8, height=4.6):
    k = kernels(); nw = 2048; noise = np.random.default_rng(3).random((nw, nw), np.float32); px = height / H

    def strip(y0, y1):
        o = np.empty((y1 - y0, W, 3), np.float32)
        k.lic(W, H, int(y0), int(y1), ctypes.c_float(px), ctypes.c_float(b), 26, 0, nw, ptr(noise), ptr(o))
        t = np.clip((o[..., 0] - .5) * 5 + .5, 0, 1)
        mag = np.log10(np.sqrt(o[..., 1]**2 + o[..., 2]**2) + 1e-9)
        c = lerp(np.clip((mag + 3.2) / 3, 0, 1), ["0b0f3c", "2b2fa8", "257de0", "00c2b0", "f2d200", "ff6a3c", "ff2d87"])
        # throats psi^4-minimal near |x - c| = alpha are not drawn: this is the tensor field only
        return c * (.3 + .95 * t[..., None])
    save(strips(strip), "ricci_tensor_field")


def solids(peak=.2):
    sys.path.insert(0, "scripts")
    from atg_clusters import SOLIDS, leg
    img = np.zeros((H, W, 3), np.float32)
    img[:] = np.array([.035, .04, .1], np.float32)
    yy = np.linspace(0, 1, H, dtype=np.float32)[:, None, None]; img += yy * np.array([.06, .02, .12], np.float32)
    R = 700; n = 2 * R; spots = [(1400, 1180), (3840, 1180), (6280, 1180), (2620, 3060), (5060, 3060)]
    k = kernels(); light = np.array([-.5, .6, .63])
    rot = lambda p, q: np.array([[np.cos(q), 0, np.sin(q)], [0, 1, 0], [-np.sin(q), 0, np.cos(q)]]) @ \
        np.array([[1, 0, 0], [0, np.cos(p), -np.sin(p)], [0, np.sin(p), np.cos(p)]])
    for (name, v), (cx, cy), l in zip(SOLIDS.items(), spots, (3, 4, 4, 6, 6)):
        v = v @ rot(.5, .6).T
        q = np.random.default_rng(0).normal(size=(20000, 3)); q /= np.linalg.norm(q, axis=1, keepdims=True)
        top = abs(np.mean([leg(l, q @ u) for u in v], axis=0)).max()
        v32 = np.ascontiguousarray(v, np.float32); o = np.empty((n, n, 2), np.float32)
        with ThreadPoolExecutor(6) as ex:
            list(ex.map(lambda j: k.solid(n, j, j + 50, ctypes.c_float(1.3), ptr(v32), len(v), l, ctypes.c_float(top),
                                          ctypes.c_float(peak), ptr(o[j:])), range(0, n, 50)))
        inside = o[..., 0] > -8; Zs = np.where(inside, o[..., 0], np.nan)
        gy, gx = np.gradient(Zs, 2.6 / n); N = np.stack([-gx, gy, np.ones_like(gx)], -1)
        N /= np.linalg.norm(N, axis=-1, keepdims=True)
        col = lerp(.5 + .5 * o[..., 1], ["1746c8", "338ced", "c9ccd6", "f47230", "ff2d55"])
        ok = inside & np.isfinite(N).all(-1); N = np.where(ok[..., None], N, 0)
        half = light + [0, 0, 1]; half = half / np.linalg.norm(half)
        sh = .22 + .85 * np.clip(N @ (light / np.linalg.norm(light)), 0, 1)
        col = col * sh[..., None] + .5 * np.clip(N @ half, 0, 1)[..., None]**60
        box = img[cy - R:cy + R, cx - R:cx + R]; box[ok] = col[ok]
    im = Image.fromarray((np.clip(img, 0, 1) * 255).astype(np.uint8))
    from PIL import ImageDraw, ImageFont
    import matplotlib
    font = lambda s: ImageFont.truetype(os.path.join(matplotlib.get_data_path(), "fonts/ttf/DejaVuSans.ttf"), s)
    dr = ImageDraw.Draw(im); rows = json.load(open("benchmarks/atg_clusters.json"))["platonic"]
    for row, (cx, cy) in zip(rows, spots):
        dr.text((cx, cy + 790), f"{row['solid']}, {row['holes']} holes", font=font(92), fill="#efefef", anchor="mm")
        dr.text((cx, cy + 905), f"1 - A/16\u03c0M\u00b2 \u2248 {row['coefficient']} \u03b4^{2 * row['degree']}", font=font(74), fill="#b4b4c0", anchor="mm")
    dr.text((W / 2, H - 120), "Trial surfaces around equal holes at the vertices, distance \u03b4M/2 from the centre. "
            "Deformation exaggerated; orange is outward, blue inward.", font=font(70), fill="#b4b4c0", anchor="mm")
    save(im, "platonic_clusters")


def bound():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    BG, INK, DIM, GRID = "#191919", "#efefef", "#9c9c9c", "#383838"
    C1, C2, C3 = "#338ced", "#e76624", "#00a888"
    plt.rcParams.update({"font.size": 11, "text.color": INK, "axes.labelcolor": DIM, "xtick.color": DIM, "ytick.color": DIM,
                         "axes.edgecolor": GRID, "axes.facecolor": BG, "figure.facecolor": BG, "axes.titlecolor": INK})
    data = json.load(open("benchmarks/near_sharp.json")); rows = data["rows"]
    fig, ax = plt.subplots(1, 3, figsize=(16, 9), gridspec_kw=dict(left=.055, right=.975, top=.74, bottom=.16, wspace=.28))
    fig.text(.055, .92, "Any number of black holes, at any distance: \u221a(A/16\u03c0) \u2264 (49/48) M", fontsize=25, weight="bold")
    fig.text(.055, .865, "A is the least area enclosing the punctures. Proved in Lean, including data with K \u2260 0; the coarea step is on paper.",
             fontsize=14, color=DIM)
    a = ax[0]; items = [("Earlier any-distance bound", (243 / 128)**.5, "1.378", C2), ("New bound", 49 / 48, "49/48 \u2248 1.0208", C1),
                        ("Best possible", 1, "1", C3)]
    for y, (n, v, t, c) in zip((2, 1, 0), items):
        a.plot([1, v], [y, y], color=c, lw=3, solid_capstyle="round"); a.plot(v, y, "o", ms=13, color=c)
        a.text(1, y + .2, n, fontsize=13); a.text(v + .018, y - .055, t, fontsize=14, weight="bold")
    a.set(xlim=(.985, 1.5), ylim=(-.5, 2.7), yticks=[], title="Constant in front of M"); a.grid(axis="x", color=GRID, lw=.7)
    a = ax[1]; L = sorted(float(s) for s in rows[0]["volume"])
    for r in rows[1:]:
        a.plot(L, [r["volume"][str(s)] for s in L], color=C1, lw=1.1, alpha=.45)
    a.axhline(1, color=C2, lw=2); a.text(.1, 1.025, "proved bound (one hole attains it)", fontsize=12)
    a.set(xscale="log", ylim=(0, 1.12), xlabel="level s (59 random clusters of 2 to 8 holes)", title="Volume where \u03c8 \u2212 1 \u2265 s, relative to (4\u03c0/3)(S/s)\u00b3")
    a.grid(color=GRID, lw=.7); pass
    a = ax[2]; x = [max(r["min_distance_over_M"], 1e-4) for r in rows[1:]]
    a.scatter(x, [r["trial"]**.5 for r in rows[1:]], s=64, color=C1, edgecolor=BG, lw=1.5, zorder=3)
    a.axhline(49 / 48, color=C2, lw=2); a.text(min(x), 1.032, "proved bound 49/48", fontsize=12)
    a.set(xscale="log", ylim=(.4, 1.1), xlabel="smallest distance between two holes, in units of M", title="Trial bound for \u221a(A/16\u03c0) / M")
    a.grid(color=GRID, lw=.7)
    for a in ax:
        a.title.set_fontsize(14); a.title.set_position((0, 1)); a.title.set_ha("left"); a.set_axisbelow(True); a.tick_params(length=0)
        for s in a.spines.values():
            s.set_visible(False)
    fig.savefig(tempfile.gettempdir() + "/bound.png", dpi=480); plt.close(fig)
    save(Image.open(tempfile.gettempdir() + "/bound.png").convert("RGB"), "near_sharp_bound")


if __name__ == "__main__":
    for name in sys.argv[1:] or ["bound", "lensing", "ricci", "solids"]:
        dict(bound=bound, lensing=lensing, ricci=ricci, solids=solids)[name]()
