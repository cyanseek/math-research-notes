"""Run with lake env python3 -I replay.py. No network calls or binary proof inputs."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
UPSTREAM = "4516c11ddaaa4ac84f40adee72e63db46855976d"
PINNED = {
    "Statements/FiniteUnions": "fa5270e6ee3cdae213e81e3116aab942723cc59188a94e0533284fad56375a0f",
    "Statements/MulticolorRamsey": "31e97bfb009f44cacc55b15cc97aa4a96f1b3423528741c7d1e0110f023c3cf9",
    "Proofs/MulticolorRamseyRecurrence": "bfa4d7a155cf63d50e6f9cbfe328f6c5f0300de7b465a342515fa779145139cb",
}
MODULES = [
    "FlagParity", "FlagDetector", "FlagSum", "FlagWord", "FlagOrient",
    "FlagSplit", "FlagBuild", "FlagCount", "FlagLayer", "FlagChange",
    "FlagBudget", "FlagMaximum", "FiniteUnionsMany", "Audit",
]
DECLARATIONS = {
    "TwoEnds.Word.total", "TwoEnds.Layer.simultaneous", "TwoEnds.Budget.cost",
    "TwoEnds.finite_unions_many", "TwoEnds.finite_unions_by_colors",
    "Checks.spaced", "Checks.cyclic_failure",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LEAN = ["lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
        "-DwarningAsError=true"]


def require(p, message):
    if not p:
        raise RuntimeError(message)


def run(root, env, source, output=None):
    cmd = [*LEAN]
    if output is not None:
        cmd += ["-o", str(output)]
    return subprocess.run([*cmd, str(source)], cwd=root, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", check=False)


def check_axioms(log):
    found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    require({d for d, _ in found} == DECLARATIONS, "missing or unexpected audit target")
    for decl, names in found:
        extra = set(names.split(", ")) - ALLOWED
        require(not extra, f"{decl} uses {extra}")


def build(root, env):
    modules = [f"LeapsInBounds/{f}" for f in PINNED] + MODULES
    for mod in modules:
        source = Path(mod + ".lean")
        data = (HERE / source).read_bytes().replace(b"\r\n", b"\n")
        sha = hashlib.sha256(data).hexdigest()
        if mod.startswith("LeapsInBounds/"):
            require(sha == PINNED[mod.split("/", 1)[1]], f"changed upstream input {mod}")
        else:
            require(not re.search(rb"\b(sorry|admit|native_decide|axiom)\b", data),
                    f"check proof source {mod}")
        path = root / source
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        result = run(root, env, source, source.with_suffix(".olean"))
        require(result.returncode == 0, f"{mod}\n{result.stdout}")
        require(path.with_suffix(".olean").is_file(), f"no compiled module for {mod}")
        print(f"checked {mod}  {sha}", flush=True)
        if mod == "Audit":
            print(result.stdout, end="")
            check_axioms(result.stdout)


def controls(root, env):
    # Only the tested part changes. The import and all positive examples
    # must elaborate first. A missing dependency never counts as rejection.
    cases = [
        ("Good", 9, 3, 986406, None),
        ("TooMuchSaving", 10, 4, 1096006, "decide"),
        ("TooNarrow", 8, 3, 876805, "decide"),
        ("WrongConclusion", 9, 3, 986405, "type mismatch"),
    ]
    for name, k, s, goal, marker in cases:
        source = Path(name + ".lean")
        code = f"""import FiniteUnionsMany
open TwoEnds LeapsInBounds
example (h : MulticolorRamsey.UpperBound {k-1} 109602) :
    FiniteUnions.UpperBound 2 {k} {goal} :=
  finite_unions_many (K:={k}) (d:=54800) (r:=2) (s:={s}) h (by decide) (by decide)
"""
        (root / source).write_bytes(code.encode())
        result = run(root, env, source)
        out = result.stdout.lower()
        if marker is None:
            require(result.returncode == 0, result.stdout)
            print(f"accepted {name}")
        else:
            errors = [line for line in out.splitlines() if "error" in line]
            require(result.returncode == 1 and len(errors) == 1 and marker in out
                    and "unknown" not in out and "failed to synthesize" not in out,
                    f"unexpected control output for {name}\n{out}")
            print(f"rejected {name}  {errors[0]}")


def main():
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    require("version 4.36.0," in version, "use the supplied lean-toolchain")
    print(f"checking three upstream sources from {UPSTREAM}")
    with tempfile.TemporaryDirectory(prefix="two-ends-") as path:
        root = Path(path).resolve()
        env = os.environ.copy()
        paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([str(root), *paths])
        build(root, env)
        controls(root, env)
    print("Verified 17 modules, 7 axiom reports, 1 positive and 3 negative elaboration tests.")


if __name__ == "__main__":
    main()
