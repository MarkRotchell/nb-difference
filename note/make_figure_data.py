"""Write the pmf values plotted in fig_shapes.tex to data/*.dat, using the Python module.

Run from this directory.
"""
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "python"))
from nbdifference import pmf  # noqa: E402

PANELS = {
    "shapes_cusped_sym": (1, 0.4, 1, 0.4),
    "shapes_cusped_asym": (1, 0.3, 1, 0.6),
    "shapes_smooth_sym": (20, 0.8, 20, 0.8),
    "shapes_smooth_asym": (5, 0.8, 20, 0.8),
}
K = range(-15, 16)

out = pathlib.Path("data")
out.mkdir(exist_ok=True)
for name, (r1, p1, r2, p2) in PANELS.items():
    values = pmf(list(K), r1, p1, r2, p2)
    with open(out / f"{name}.dat", "w", encoding="utf-8", newline="\n") as f:
        f.write(f"# pmf at r1={r1} p1={p1} r2={r2} p2={p2}\n# k pmf\n")
        for k, v in zip(K, values):
            f.write(f"{k} {v:.10e}\n")
print(f"{len(PANELS)} files written")
