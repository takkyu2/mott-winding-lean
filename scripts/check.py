#!/usr/bin/env python3
"""Check the public sources, build once with Lake, and audit all declarations."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
AX = ["propext", "Classical.choice", "Quot.sound"]
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
MATHLIB_LOCK = "11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5"
PERSON = dict(name="Kou Misaki", github="takkyu2", orcid="0009-0002-7439-7066")

GOALS = [
    ("MottWinding.timed_law", "Solution.lean", "rec"),
    ("MottWinding.timed_wq", "Solution.lean", "rec"),
    ("MottWinding.timed_cancellation", "Solution.lean", "rec"),
    ("MottWinding.giant_cancellation", "Solution.lean", "rec"),
    ("MottWinding.path_law", "Solution.lean", "rec"),
    ("MottWinding.ordered_wq", "Solution.lean", "rec"),
    ("MottWinding.model", "Solution.lean", "direct"),
    ("MottWinding.finite", "Solution.lean", "direct"),
    ("MottWinding.wq", "Solution.lean", "direct"),
    ("MottWinding.uniform", "Solution.lean", "direct"),
    ("MottWinding.w3", "Solution.lean", "direct"),
    ("MottWinding.fixed_parameters", "Solution.lean", "direct"),
    ("MottWinding.exact_event", "Solution.lean", "direct"),
    ("MottWinding.integrals", "Solution.lean", "direct"),
    ("MottWinding.uniform_integrals", "Solution.lean", "direct"),
    ("MottWinding.ordered_time", "Solution.lean", "rec"),
    ("MottWinding.physical_limits", "Solution.lean", "direct"),
    ("MottWinding.full_support", "Solution.lean", "rec"),
    ("MottWinding.macro_moment", "Solution.lean", "rec"),
    ("MottWinding.macro_pair", "Solution.lean", "rec"),
    ("MottWinding.macro_winding", "Solution.lean", "rec"),
    ("MottWinding.macro_cancellation", "Solution.lean", "rec"),
    ("MottWinding.tagged_winding", "Solution.lean", "rec"),
    ("MottWinding.fixed_tags", "Solution.lean", "rec"),
    ("MottWinding.joint_winding", "Solution.lean", "rec"),
]
TARGETS = [name for name, _, _ in GOALS]
CHECKS = [
    Path("Axioms.lean"),
    Path("scripts/Interface.lean"),
    Path("scripts/Downstream.lean"),
]
SUPPORT = list(map(Path, (
    ".github/workflows/palomar-preflight.yml",
    "CITATION.cff",
    "LICENSE",
    "lean-toolchain",
    "lake-manifest.json",
    "lakefile.toml",
    "formalization.yaml",
    "comparator.json",
    "docs/finite-checks.out",
    "scripts/check.py",
    "scripts/finite_checks.py",
    "scripts/verify.sh",
    "scripts/compare.sh",
)))
BAN = re.compile(
    r"\b(sorry|admit|axiom|axioms|native_decide|implemented_by|extern|sorryAx|"
    r"ofReduceBool|ofReduceNat|unsafe|run_tac|run_cmd|elab|macro|opaque|"
    r"partial\s+def|set_heartbeats|compiler_ignore|trustCompiler|debug_skipKernelTC)\b"
)
COMPILED = {".olean", ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace"}
PINNED = {
    "LICENSE": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
    "lakefile.toml": "5c06a591e5fc6f8e2223d81a4f2e6793ab20834e1cd09c5acd980db1e03df5f6",
    "lake-manifest.json": "d4b4c3c0a8443f0a29f9130d329415fa3eabc96c121c7bee2cf5aae96d006587",
}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(path):
    return Path(path).read_text(encoding="utf-8")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def manifest(files):
    return "".join(
        f"{digest(p.read_bytes())}  {p.as_posix()}\n"
        for p in sorted(files, key=lambda p: p.as_posix())
    )


def load(path):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), f"Duplicate JSON key in {path}")
        return obj
    return json.loads(read(path), object_pairs_hook=unique)


def metadata():
    cfg = load("comparator.json")
    require(
        cfg == dict(
            challenge_module="Challenge",
            solution_module="Solution",
            theorem_names=TARGETS,
            permitted_axioms=AX,
        ),
        "Unexpected comparator configuration",
    )
    meta = load("formalization.yaml")  # JSON subset of YAML; no external parser required
    project = meta["project"]
    require(
        meta["version"] == "v0.4"
        and project["license"] == "Apache-2.0"
        and project["authors"] == [PERSON]
        and project["responsible_maintainers"] == [PERSON["name"]]
        and 0 < len(project["name"]) <= 300
        and 0 < len(project["description"]) <= 10000,
        "Unexpected project metadata",
    )
    require(meta["repository"] == {"role": "substantive-development"}, "Unexpected repository role")
    adapted, *references = meta["sources"]
    require(
        adapted["title"] == "Macroscopic Permutation Cycles Without Superfluidity in the Three-Dimensional Bose–Hubbard Model"
        and adapted["authors"] == [PERSON]
        and adapted["type"] == "paper"
        and adapted["relationship"] == "adapts"
        and adapted.get("id") == "https://hexagonmath.org/2612.06688v1"
        and adapted.get("location") == "Hexagon 2612.06688v1 (2026)"
        and adapted.get("note")
        and all(src.get("type") != "original-proof" for src in meta["sources"]),
        "Unexpected proof provenance",
    )
    require(
        len(references) >= 1
        and all(
            ref["relationship"] == "background"
            and ref["type"] == "paper"
            and ref["title"]
            and ref["location"]
            and ref["authors"]
            and all(isinstance(a, str) and a.strip() for a in ref["authors"])
            for ref in references
        ),
        "Unexpected background references",
    )
    methods = meta["automation"]["methods"]
    require(
        meta["classification"] == dict(
            arxiv=["math-ph", "cond-mat.quant-gas"],
            msc2020=["82B10", "82B20", "82B41"],
        )
        and len(methods) == 1
        and methods[0].get("method") == "agent"
        and methods[0].get("framework") == "OpenAI Codex"
        and methods[0].get("tool_setup")
        and methods[0].get("prompting_notes")
        and meta["review"]["status"] == "self-assessed"
        and meta["fidelity"]["divergences"],
        "Unexpected classification, automation, or review metadata",
    )
    related = meta["related_formalizations"]
    require(
        isinstance(related, list)
        and len(related) >= 1
        and all(
            isinstance(item, dict)
            and isinstance(item.get("id"), str)
            and item["id"].startswith("https://")
            and isinstance(item.get("relationship"), str)
            and item["relationship"].strip()
            for item in related
        ),
        "Unexpected related_formalizations metadata",
    )
    status = meta["status"]
    require(
        meta["alignment"] == {"targets": TARGETS}
        and status["sorry_count"] == status["sorry_in_definitions"] == 0
        and status["axioms"] == AX
        and status["main_results"] == [
            dict(
                declaration=decl,
                file=path,
                sorry_count=0,
                axioms=AX,
                comparator_config="comparator.json",
                literature_dependencies=[],
            )
            for decl, path, _ in GOALS
        ],
        "Result metadata does not match the public interface",
    )
    cff = read("CITATION.cff")
    require(
        f'title: "{project["name"]} (Lean 4 Formalization)"' in cff
        and 'affiliation: "Sakana AI"' in cff
        and 'repository-code: "https://github.com/takkyu2/mott-winding-lean"' in cff
        and "license: Apache-2.0" in cff
        and f'https://orcid.org/{PERSON["orcid"]}' in cff,
        "Citation metadata mismatch",
    )
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    for name, expected in PINNED.items():
        require(digest(Path(name).read_bytes()) == expected, f"Unexpected {name}")


def files():
    for folder, dirs, names in os.walk("."):
        dirs[:] = sorted(d for d in dirs if d not in (".lake", ".git", "__pycache__"))
        for d in dirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink at {folder}/{d}")
        for name in sorted(names):
            if name in (".git", ".DS_Store"):
                continue
            p = Path(folder, name)
            require(
                p.is_file() and not p.is_symlink() and p.suffix not in COMPILED,
                f"Unexpected file type at {p}",
            )
            require(
                not p.read_bytes().startswith(b"version https://git-lfs.github.com/spec/v1"),
                f"LFS pointer at {p}",
            )
            yield p


def statements():
    spec = read("Challenge.lean")
    sorry_blocks = [
        m.group(1)
        for m in re.finditer(r"^theorem (\w+)[^\n]*(?:\n(?!theorem ).*)*", spec, re.M)
        if re.search(r":= by sorry$", m.group(0), re.M)
    ]
    short_names = [name.split(".")[-1] for name in TARGETS]
    require(
        len(sorry_blocks) == len(TARGETS) == spec.count("sorry"),
        "Unexpected statement placeholder count in Challenge.lean",
    )
    require(sorry_blocks == short_names, "Challenge theorem inventory mismatch")
    for decl, path, _ in GOALS:
        short = decl.split(".")[-1]
        require(
            re.search(rf"^theorem {re.escape(short)}\b", read(path), re.M),
            f"Missing declaration {decl} in {path}",
        )
    spec = re.sub(r":= by sorry$", ":= by", spec, flags=re.M)
    require(
        re.findall(r"^#print axioms (\S+)$", read(CHECKS[0]), re.M) == TARGETS,
        "Axioms.lean is not synchronized with comparator.json",
    )
    return spec


def restate():
    """Re-elaborate Challenge.lean in a fresh namespace and prove each goal via Solution."""
    code = read("Challenge.lean")
    code = code.replace(
        "public import Mathlib.Data.EReal.Basic",
        "public import Mathlib.Data.EReal.Basic\npublic import Solution",
        1,
    )
    code = code.replace("namespace MottWinding\n", "namespace Restated\n", 1)
    code = code.replace("\nend MottWinding", "\nend Restated", 1)
    bridge = """
namespace RestatedBridge

private theorem legal_eq {L : ℕ} (x : MottWinding.Named L) (v : List (MottWinding.Hop L)) :
    Restated.legal x v = MottWinding.legal x v := by
  induction v generalizing x with
  | nil => rfl
  | cons e tail ih =>
    change (x e.2 = MottWinding.src e.1 ∧
        Restated.legal (MottWinding.updateLabel x e) tail) =
      (x e.2 = MottWinding.src e.1 ∧
        MottWinding.legal (MottWinding.updateLabel x e) tail)
    rw [ih]

private theorem ordered_eq {L : ℕ} (U t β : ℝ) (x : MottWinding.Named L) (v : List (MottWinding.Hop L)) :
    Restated.ordered U t β x v = MottWinding.ordered U t β x v := by
  induction v generalizing β x with
  | nil => rfl
  | cons e tail ih =>
    change (if x e.2 = MottWinding.src e.1 then
        ∫ u in (0:ℝ)..β, Real.exp (-(β - u) * U * MottWinding.potential (MottWinding.occupation x)) *
          t * Restated.ordered U t u (MottWinding.updateLabel x e) tail
      else 0) =
      (if x e.2 = MottWinding.src e.1 then
        ∫ u in (0:ℝ)..β, Real.exp (-(β - u) * U * MottWinding.potential (MottWinding.occupation x)) *
          t * MottWinding.ordered U t u (MottWinding.updateLabel x e) tail
      else 0)
    by_cases h : x e.2 = MottWinding.src e.1
    · simp only [h, ↓reduceIte]
      exact congrArg (fun f => intervalIntegral f 0 β MeasureTheory.volume)
        (funext fun u => congrArg _ (ih u _))
    · simp only [h, ↓reduceIte]

private theorem clocks_eq {L : ℕ} (U t β : ℝ) (x : MottWinding.Named L) (v : List (MottWinding.Hop L))
    (u : Fin v.length → ℝ) :
    Restated.clocks U t β x v u = MottWinding.clocks U t β x v u := by
  induction v generalizing β x with
  | nil => rfl
  | cons e tail ih =>
    change (if x e.2 = MottWinding.src e.1 ∧ 0 < u 0 ∧ u 0 < β then
        Real.exp (-(β - u 0) * U * MottWinding.potential (MottWinding.occupation x)) * t *
          Restated.clocks U t (u 0) (MottWinding.updateLabel x e) tail
            (fun j => u j.succ)
      else 0) =
      (if x e.2 = MottWinding.src e.1 ∧ 0 < u 0 ∧ u 0 < β then
        Real.exp (-(β - u 0) * U * MottWinding.potential (MottWinding.occupation x)) * t *
          MottWinding.clocks U t (u 0) (MottWinding.updateLabel x e) tail
            (fun j => u j.succ)
      else 0)
    by_cases h : x e.2 = MottWinding.src e.1 ∧ 0 < u 0 ∧ u 0 < β
    · simp only [h]
      exact congrArg _ (ih (u 0) _ _)
    · simp only [h, ↓reduceIte]

private theorem legal_fn_eq {L : ℕ} :
    @Restated.legal L = @MottWinding.legal L :=
  funext fun x => funext fun v => legal_eq x v

private theorem ordered_fn_eq {L : ℕ} :
    @Restated.ordered L = @MottWinding.ordered L :=
  funext fun U => funext fun t => funext fun β => funext fun x => funext fun v =>
    ordered_eq U t β x v

private theorem pathMass_fn_eq {L : ℕ} :
    @Restated.pathMass L = @MottWinding.pathMass L := by
  funext U t β p
  change (if MottWinding.endpoint p.2.1 p.2.2 = p.2.1 ∘ p.1 then
      Restated.ordered U t β p.2.1 p.2.2 / (Nat.factorial (L^3) * MottWinding.Z L (t/U) (β*U))
    else 0) =
    (if MottWinding.endpoint p.2.1 p.2.2 = p.2.1 ∘ p.1 then
      MottWinding.ordered U t β p.2.1 p.2.2 / (Nat.factorial (L^3) * MottWinding.Z L (t/U) (β*U))
    else 0)
  rw [ordered_eq]

private theorem stampDensity_fn_eq {L : ℕ} :
    @Restated.stampDensity L = @MottWinding.stampDensity L := by
  funext U t β z
  change (if MottWinding.endpoint z.1.2.1 z.1.2.2 = z.1.2.1 ∘ z.1.1 then
      (Nat.factorial (L^3) * MottWinding.Z L (t/U) (β*U))⁻¹ *
        Restated.clocks U t β z.1.2.1 z.1.2.2 z.2
    else 0) =
    (if MottWinding.endpoint z.1.2.1 z.1.2.2 = z.1.2.1 ∘ z.1.1 then
      (Nat.factorial (L^3) * MottWinding.Z L (t/U) (β*U))⁻¹ *
        MottWinding.clocks U t β z.1.2.1 z.1.2.2 z.2
    else 0)
  rw [clocks_eq]

private theorem timedGibbs_fn_eq (L : ℕ) :
    Restated.timedGibbs L = MottWinding.timedGibbs L := by
  funext U t β
  change (MottWinding.timedBase L).withDensity
      (fun z => ENNReal.ofReal (Restated.stampDensity U t β z)) =
    (MottWinding.timedBase L).withDensity
      (fun z => ENNReal.ofReal (MottWinding.stampDensity U t β z))
  rw [stampDensity_fn_eq]

private theorem timedI_fn_eq (L : ℕ) :
    Restated.timedI L = MottWinding.timedI L := by
  funext U t β i
  change (∫ z, MottWinding.pathSelf i z.1 ∂Restated.timedGibbs L U t β) =
    (∫ z, MottWinding.pathSelf i z.1 ∂MottWinding.timedGibbs L U t β)
  rw [timedGibbs_fn_eq]

private theorem timedJ_fn_eq (L : ℕ) :
    Restated.timedJ L = MottWinding.timedJ L := by
  funext U t β i
  change (∫ z, MottWinding.pathCross i z.1 ∂Restated.timedGibbs L U t β) =
    (∫ z, MottWinding.pathCross i z.1 ∂MottWinding.timedGibbs L U t β)
  rw [timedGibbs_fn_eq]

private theorem admissible_fn_eq {L : ℕ} :
    @Restated.admissible L = @MottWinding.admissible L := by
  funext β z
  change (StrictAnti z.2 ∧ (∀ j, z.2 j ∈ Set.Ioo (0:ℝ) β) ∧
      Restated.legal z.1.2.1 z.1.2.2 ∧
      MottWinding.endpoint z.1.2.1 z.1.2.2 = z.1.2.1 ∘ z.1.1 ∧
      ∀ i : MottWinding.Axis, (∀ A ∈ MottWinding.cycles z.1.1, ∃ k : ℤ, MottWinding.pathLift i z.1 A = L * k) ∧
        ∃ k : ℤ, (z.1.2.2.map fun e => MottWinding.step e.1 i).sum = L * k ∧ MottWinding.totalTurns i z.1 = k) =
    (StrictAnti z.2 ∧ (∀ j, z.2 j ∈ Set.Ioo (0:ℝ) β) ∧
      MottWinding.legal z.1.2.1 z.1.2.2 ∧
      MottWinding.endpoint z.1.2.1 z.1.2.2 = z.1.2.1 ∘ z.1.1 ∧
      ∀ i : MottWinding.Axis, (∀ A ∈ MottWinding.cycles z.1.1, ∃ k : ℤ, MottWinding.pathLift i z.1 A = L * k) ∧
        ∃ k : ℤ, (z.1.2.2.map fun e => MottWinding.step e.1 i).sum = L * k ∧ MottWinding.totalTurns i z.1 = k)
  rw [legal_eq]

private theorem timedLaw_eq : Restated.TimedLaw = MottWinding.TimedLaw := by
  unfold Restated.TimedLaw MottWinding.TimedLaw
  simp only [timedGibbs_fn_eq, stampDensity_fn_eq, pathMass_fn_eq, admissible_fn_eq,
    timedI_fn_eq, timedJ_fn_eq]
  rfl

private theorem timedWQ_eq : Restated.TimedWQ = MottWinding.TimedWQ := by
  unfold Restated.TimedWQ MottWinding.TimedWQ
  simp only [timedGibbs_fn_eq, timedI_fn_eq, timedJ_fn_eq]
  rfl

private theorem timedCancellation_eq :
    Restated.TimedCancellation = MottWinding.TimedCancellation := by
  unfold Restated.TimedCancellation MottWinding.TimedCancellation
  simp only [timedGibbs_fn_eq, timedI_fn_eq, timedJ_fn_eq]
  rfl

private theorem giantCancellation_eq :
    Restated.GiantCancellation = MottWinding.GiantCancellation := by
  unfold Restated.GiantCancellation MottWinding.GiantCancellation
  simp only [timedGibbs_fn_eq]
  rfl

private theorem pathLaw_eq : Restated.PathLaw = MottWinding.PathLaw := by
  unfold Restated.PathLaw MottWinding.PathLaw
  simp only [pathMass_fn_eq]
  rfl

private theorem orderedWQ_eq : Restated.OrderedWQ = MottWinding.OrderedWQ := rfl

private theorem orderedTime_eq :
    Restated.OrderedTime = MottWinding.OrderedTime := by
  unfold Restated.OrderedTime MottWinding.OrderedTime
  simp only [ordered_fn_eq, pathMass_fn_eq, legal_fn_eq]
  rfl

private theorem fullSupport_eq :
    Restated.FullSupport = MottWinding.FullSupport := by
  unfold Restated.FullSupport MottWinding.FullSupport
  simp only [pathMass_fn_eq]
  rfl

private theorem macroMoment_eq :
    Restated.MacroMoment = MottWinding.MacroMoment := by
  unfold Restated.MacroMoment MottWinding.MacroMoment
  simp only [timedGibbs_fn_eq]
  rfl

private theorem macroPair_eq :
    Restated.MacroPair = MottWinding.MacroPair := by
  unfold Restated.MacroPair MottWinding.MacroPair
  simp only [timedGibbs_fn_eq]
  rfl

private theorem macroWinding_eq :
    Restated.MacroWinding = MottWinding.MacroWinding := by
  unfold Restated.MacroWinding MottWinding.MacroWinding
  simp only [timedGibbs_fn_eq]
  rfl

private theorem macroCancellation_eq :
    Restated.MacroCancellation = MottWinding.MacroCancellation := by
  unfold Restated.MacroCancellation MottWinding.MacroCancellation
  simp only [timedGibbs_fn_eq]
  rfl

private theorem taggedWinding_eq :
    Restated.TaggedWinding = MottWinding.TaggedWinding := by
  unfold Restated.TaggedWinding MottWinding.TaggedWinding
  simp only [timedGibbs_fn_eq]
  rfl

private theorem fixedTags_eq :
    Restated.FixedTags = MottWinding.FixedTags := by
  unfold Restated.FixedTags MottWinding.FixedTags
  simp only [timedGibbs_fn_eq]
  rfl

private theorem jointWinding_eq :
    Restated.JointWinding = MottWinding.JointWinding := by
  unfold Restated.JointWinding MottWinding.JointWinding
    Restated.JointAxis MottWinding.JointAxis
  simp only [timedGibbs_fn_eq, timedI_fn_eq, timedJ_fn_eq]
  rfl

end RestatedBridge

"""
    code = code.replace("\nend Spec\n", "\nend Spec\n" + bridge, 1)
    bridge_eq = {
        "MottWinding.timed_law": "RestatedBridge.timedLaw_eq",
        "MottWinding.timed_wq": "RestatedBridge.timedWQ_eq",
        "MottWinding.timed_cancellation": "RestatedBridge.timedCancellation_eq",
        "MottWinding.giant_cancellation": "RestatedBridge.giantCancellation_eq",
        "MottWinding.path_law": "RestatedBridge.pathLaw_eq",
        "MottWinding.ordered_wq": "RestatedBridge.orderedWQ_eq",
        "MottWinding.ordered_time": "RestatedBridge.orderedTime_eq",
        "MottWinding.full_support": "RestatedBridge.fullSupport_eq",
        "MottWinding.macro_moment": "RestatedBridge.macroMoment_eq",
        "MottWinding.macro_pair": "RestatedBridge.macroPair_eq",
        "MottWinding.macro_winding": "RestatedBridge.macroWinding_eq",
        "MottWinding.macro_cancellation": "RestatedBridge.macroCancellation_eq",
        "MottWinding.tagged_winding": "RestatedBridge.taggedWinding_eq",
        "MottWinding.fixed_tags": "RestatedBridge.fixedTags_eq",
        "MottWinding.joint_winding": "RestatedBridge.jointWinding_eq",
    }
    for decl, _, kind in GOALS:
        if kind == "direct":
            repl = f":= _root_.{decl}"
        else:
            repl = f":= {bridge_eq[decl]}.mpr _root_.{decl}"
        code = code.replace(":= by sorry", repl, 1)
    require("sorry" not in code and "import Challenge" not in code, "Restatement not independent")
    return code + "\nset_option pp.fullNames true\n\n" + "".join(
        f"#print axioms Restated.{name.split('.')[-1]}\n" for name in TARGETS
    )


def check_graph(graph):
    """Verify that the solution import graph is acyclic and every module is reachable."""
    parents = {}
    while len(parents) < len(graph):
        ready = [m for m, prev in graph.items() if m not in parents and prev <= parents.keys()]
        require(ready, "Import cycle or missing module in Solution graph")
        for m in ready:
            parents[m] = graph[m].union(*(parents[x] for x in graph[m]))
    require(parents["Solution"] == graph.keys() - {"Solution"}, "Unreachable proof module")


def audit():
    metadata()
    release = set(files())
    total = sum(p.stat().st_size for p in release)
    lean = {p for p in release if p.suffix == ".lean"}
    require(total <= 500 * 2**20 and set(SUPPORT) <= release, "Check release files and size cap")
    extra = release - lean - set(SUPPORT) - {Path("README.md"), Path(".gitignore")}
    require(all(p.parts[0] == "docs" for p in extra), f"Unexpected files outside docs: {extra}")
    require(
        all(Path(n).stat().st_size <= 2**20 for n in ["lakefile.toml", "comparator.json", "LICENSE"])
        and Path("formalization.yaml").stat().st_size <= 256 * 1024,
        "Configuration or license file exceeds Palomar size cap",
    )
    require(not Path("lakefile.lean").exists(), "Expected only lakefile.toml")
    challenge = Path("Challenge.lean")
    proof = {
        Path("BaseSolution.lean"),
        Path("Specification.lean"),
        Path("PublicSpec.lean"),
        Path("Solution.lean"),
        *Path("Mott").glob("*.lean"),
        *Path("Winding").glob("*.lean"),
    }
    require(lean == proof | {challenge, *CHECKS} and len(proof) == 1032, "Unexpected Lean inventory")
    require(
        len(read(challenge).splitlines()) <= 1000 and challenge.stat().st_size <= 100 * 1024,
        "Challenge.lean exceeds hard Palomar size cap",
    )
    clean_spec = statements()
    graph = {}
    for p in sorted(lean):
        code = read(p)
        require(code.startswith("module\n") and len(code.splitlines()) <= 10000, f"Header or lines: {p}")
        if p == Path("scripts/Interface.lean"):
            continue
        scan = clean_spec if p == challenge else code
        if p in (Path("Axioms.lean"), Path("scripts/Downstream.lean")):
            scan = re.sub(r"^#print axioms [^\n]+$", "", scan, flags=re.M)
        hit = BAN.search(scan)
        require(not hit, f"Prohibited token in {p}: {hit and hit[0]}")
        if p in CHECKS:
            continue
        imports = re.findall(r"^(?:public )?import (.+)$", code, re.M)
        if p == challenge:
            require(
                imports and all(re.fullmatch(r"Mathlib(?:\.\w+)*", n) for n in imports),
                "Challenge.lean may import only Mathlib modules",
            )
            continue
        require(
            all(
                re.fullmatch(r"(?:Mathlib|Mott|Winding)(?:\.\w+)*|BaseSolution|Specification|PublicSpec", n)
                for n in imports
            ),
            f"Unapproved import in {p}",
        )
        mod = ".".join(p.with_suffix("").parts)
        if mod.startswith("Mott."):
            require(
                all(n.startswith(("Mott.", "Mathlib.")) for n in imports),
                f"Unexpected non-Mott import in vendored module {p}",
            )
        graph[mod] = {n for n in imports if not n.startswith("Mathlib.")}
    check_graph(graph)
    print(
        f"Package: {len(release)} files, {total} bytes. Lean: {len(lean)} files, "
        f"maximum {max(len(read(p).splitlines()) for p in lean)} lines."
    )
    print(
        f"Challenge: {len(read(challenge).splitlines())} lines, {challenge.stat().st_size} bytes. "
        f"{len(TARGETS)} statement slots, none in proof files."
    )
    print(f"Solution: {len(graph)} modules, all reachable from Solution.")
    rows = manifest(lean | set(SUPPORT))
    print(f"Lean SHA256   {digest(manifest(lean).encode())}")
    print(f"Inputs SHA256 {digest(rows.encode())}", flush=True)
    return graph, rows


def capture(*cmd):
    return subprocess.check_output(cmd, encoding="utf-8").strip()


def pinned():
    version = capture("lean", "--version")
    require("version 4.36.0," in version and LEAN in version, f"Unexpected Lean: {version}")
    print(version)
    print(capture("lake", "--version"))
    deps = load("lake-manifest.json")["packages"]
    require([(d["inputRev"], d["rev"]) for d in deps if d["name"] == "mathlib"] == [(MATHLIB, MATHLIB)],
            "Unexpected Mathlib pin")
    lock = Path(".lake/packages/mathlib/lake-manifest.json")
    require(lock.is_file() and digest(lock.read_bytes()) == MATHLIB_LOCK,
            "Fetch pinned Mathlib cache first or check Mathlib lockfile")
    inherited = [d for d in deps if d["inherited"]]
    require(
        len(inherited) == len(deps) - 1
        and inherited == [dict(d, inherited=True) for d in load(lock)["packages"]],
        "Inherited packages do not match Mathlib's upstream lockfile",
    )
    for d in deps:
        root = Path(".lake/packages", d["name"])
        require(root.is_dir(), f"Fetch pinned dependencies first. Missing {root}")
        git = ("git", "-C", str(root))
        require(capture(*git, "rev-parse", "HEAD") == d["rev"], f"Wrong revision for {root}")
        subprocess.run([*git, "diff", "--quiet", "HEAD", "--"], check=True)
        require(
            not capture(*git, "ls-files", "--others", "--exclude-standard", "--", "*.lean"),
            f"Untracked Lean source in {root}",
        )
    require(
        read(".lake/packages/mathlib/lean-toolchain") == read("lean-toolchain"),
        "Mathlib and project toolchains must match",
    )
    print(f"All {len(deps)} pinned dependency trees clean. Mathlib {MATHLIB}.", flush=True)


def run(label, args, env=None):
    start = time.monotonic()
    print(f"Starting {label}", flush=True)
    out = []
    with subprocess.Popen(
        args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env, encoding="utf-8"
    ) as proc:
        for line in proc.stdout:
            print(line, end="", flush=True)
            out.append(line)
        rc = proc.wait()
    require(rc == 0, f"{label} failed with code {rc}")
    print(f"Completed {label} in {time.monotonic() - start:.2f} s", flush=True)
    return "".join(out)


def check_axioms(output, expected):
    found = []
    for line in re.sub(r",\n[ \t]+", ", ", output).splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        if m:
            used = [name.strip() for name in m[2].split(",")]
            require(len(used) == len(set(used)) and set(used) <= set(AX),
                    "Unexpected axiom report: " + line)
            found.append(m[1])
    require(found == expected, f"Axiom order or coverage mismatch: {found} != {expected}")


def warnings(output, statements=False):
    expected = (
        [i for i, line in enumerate(read("Challenge.lean").splitlines(), 1)
         if line.startswith("theorem ") and line.split()[1] in {t.split(".")[-1] for t in TARGETS}]
        if statements else []
    )
    found = [line for line in output.splitlines() if "warning:" in line.lower()]
    positions = []
    for line in found:
        m = re.search(r"Challenge\.lean:(\d+):\d+: (?:warning: )?declaration uses .sorry.", line)
        require(m, f"Unexpected warning: {line}")
        positions.append(int(m[1]))
    require(sorted(positions) == expected, "Unexpected warnings or missing statement placeholders")


def build(graph, hashes):
    start = time.monotonic()
    threads = (
        "LEAN_NUM_THREADS LEAN_IMPORT_WORKERS OMP_NUM_THREADS OPENBLAS_NUM_THREADS "
        "MKL_NUM_THREADS VECLIB_MAXIMUM_THREADS BLIS_NUM_THREADS NUMEXPR_NUM_THREADS"
    )
    jobs = os.environ.get("JOBS", "")
    require(
        all(os.environ.get(t) == "1" for t in threads.split())
        and os.environ.get("PYTHONHASHSEED") == "0"
        and jobs in ("1", "2")
        and not os.environ.get("LEAN_PATH"),
        "Run via ./scripts/verify.sh (VERIFY_JOBS=1 or 2)",
    )
    workers = int(jobs)
    print(f"Up to {workers} worker(s), one thread per Lean worker, PYTHONHASHSEED=0.")
    pinned()
    lake = ["lake", "--no-cache", "--no-ansi"]
    work = Path(tempfile.mkdtemp(prefix="verify-", dir=".lake")).resolve().relative_to(ROOT)
    print(f"Build directory: {work}", flush=True)
    (work / "sources.sha256").write_text(hashes, encoding="utf-8")
    (work / "modules.txt").write_text("".join(m + "\n" for m in sorted(graph)), encoding="utf-8")
    (work / "Restated.lean").write_text(restate(), encoding="utf-8")
    old = Path(".lake/build")
    if old.exists():
        require(not old.is_symlink(), "Unexpected symlink for project build directory")
        old.rename(work / "preexisting")
        print("Preserved previous local artifacts outside the build path.", flush=True)
    out_c = run("Challenge", [*lake, "build", "Challenge"])
    warnings(out_c, statements=True)
    out_s = run("Solution", [*lake, "build", "Solution"])
    warnings(out_s)
    built = set(
        re.findall(
            r"Built ((?:Mott\.\w+|Winding\.\w+|BaseSolution|Specification|PublicSpec|Challenge|Solution))\b",
            out_c + "\n" + out_s,
        )
    )
    require(built == set(graph) | {"Challenge"}, "Incomplete clean build coverage")
    env = os.environ.copy()
    env["LEAN_PATH"] = capture("lake", "env", "printenv", "LEAN_PATH")
    project = (ROOT / ".lake/build/lib/lean").resolve()
    paths = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep)]
    for mod in [*graph, "Challenge"]:
        obj = Path(*mod.split(".")).with_suffix(".olean")
        require([p for p in paths if (p / obj).exists()] == [project], f"Missing or shadowed {mod}")
    lean = ["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true"]

    def check_lean(path, names):
        result = subprocess.run(
            [*lean, str(path)], env=env, encoding="utf-8",
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        require(result.returncode == 0, f"Lean failed on {path}:\n{result.stdout}")
        check_axioms(result.stdout, names)
        return str(path), result.stdout

    def check_finite():
        result = subprocess.run(
            [sys.executable, "-B", "scripts/finite_checks.py"],
            encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        require(result.returncode == 0, f"finite_checks.py failed:\n{result.stdout}")
        require(result.stdout == read("docs/finite-checks.out"),
                "Finite-volume arithmetic output differs from docs/finite-checks.out")
        return "scripts/finite_checks.py", result.stdout

    tasks = [
        (check_lean, CHECKS[0], TARGETS),
        (check_lean, work / "Restated.lean", ["Restated." + n.split(".")[-1] for n in TARGETS]),
        (
            check_lean,
            Path("scripts/Downstream.lean"),
            [
                "_private.scripts.Downstream.0.DownstreamCheck.timed_curvature",
                "_private.scripts.Downstream.0.DownstreamCheck.timed_uniform_cancellation",
                "_private.scripts.Downstream.0.DownstreamCheck.joint_shared_thresholds",
                "_private.scripts.Downstream.0.DownstreamCheck.conditioned_macro_winding",
            ],
        ),
        (check_finite,),
    ]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [pool.submit(fn, *args) for fn, *args in tasks]
        for fut in futures:
            label, output = fut.result()
            print(f"--- {label} ---\n{output}", end="", flush=True)
    print(
        f"Checked {len(TARGETS)} public targets, {len(TARGETS)} independent restatements, "
        "downstream physical-unit checks, and exact finite-volume arithmetic."
    )
    lib = Path(capture("lean", "--print-prefix"), "lib/lean")
    ext = "dylib" if sys.platform == "darwin" else "so"
    out_i = run(
        "module, declaration and interface audit",
        [
            "lean", "-j1", f"--load-dynlib={lib}/libLake_shared.{ext}", "--run",
            "scripts/Interface.lean", "comparator.json", str(work / "modules.txt"),
        ],
        env,
    )
    warnings(out_i)
    require(
        "Checked module inventory for all 1032 solution modules." in out_i
        and "165 model declarations match, including their definition bodies." in out_i
        and "Verified types and dependencies for all 25 comparison targets." in out_i,
        "Incomplete interface audit",
    )
    require(audit() == (graph, hashes), "Inputs changed during the build")
    print(f"All local Lean checks passed in {time.monotonic() - start:.2f} s.", flush=True)


def main():
    args = sys.argv[1:]
    require(args in ([], ["--sources"], ["--manifest"]), "Expected --sources or --manifest")
    graph, rows = audit()
    if args == ["--manifest"]:
        require(read("docs/verification/sources.sha256") == rows, "Verification manifest mismatch")
        print("Verified Lean and support file fingerprints.")
    elif not args:
        build(graph, rows)


if __name__ == "__main__":
    main()
