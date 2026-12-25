"""Every name in \\lean{...} of both appendices must be a checked theorem.

Usage: python checks/lean_names.py ROOT [ROOT ...], where the first root holds names.txt and the others hold further Lean sources.
A name Module.theorem is found if it occurs in names.txt, or if a file Module.lean or a namespace Module contains a theorem or lemma of this name."""
import glob, io, os, re, sys
roots = sys.argv[1:]; names = set()
for l in io.open(os.path.join(roots[0], "names.txt"), encoding="utf-8"): names.update(re.findall(r"[A-Za-z_][\w.']*", l))
used = {}
skip = {"proofs/01_setting.tex", "further/01_overview.tex", "further/11_left_out.tex"}
tex_files = [
    f for f in ["supplement.tex"] + sorted(glob.glob("part*.tex")) + sorted(glob.glob("proofs/*.tex")) + sorted(glob.glob("further/*.tex"))
    if os.path.exists(f) and f not in skip
]
for f in tex_files:
    for x in re.findall(r"\\lean\{([^}]*)\}", io.open(f, encoding="utf-8").read()): used.setdefault(x.replace("\\_", "_"), set()).add(os.path.basename(f))
src = {}
for root in roots:
    for d, dirs, fs in os.walk(root):
        dirs[:] = [x for x in dirs if x not in (".lake", "build")]
        for f in fs:
            if f.endswith(".lean"): src[os.path.join(d, f)] = io.open(os.path.join(d, f), encoding="utf-8").read()
print(len(used), "names used,", len(names), "words in names.txt,", len(src), "Lean files"); bad = 0
for u in sorted(used):
    if any(n == u or n.endswith("." + u) for n in names): continue
    ns, th = u.rsplit(".", 1); last = ns.rsplit(".", 1)[-1]
    has = lambda t: re.search(r"(theorem|lemma)\s+(\w+\.)*" + re.escape(th) + r"(?![\w'])", t)
    hit = [p for p, t in src.items() if has(t) and (os.path.basename(p) == last + ".lean" or re.search(r"namespace\s+(\w+\.)*" + re.escape(ns) + r"(?![\w.])", t))]
    if hit: print("only in the source:", u, os.path.relpath(hit[0], next(r for r in roots if hit[0].startswith(r))), sorted(used[u]))
    else: bad += 1; print("NOT FOUND:", u, sorted(used[u]))
print("not found:", bad)
