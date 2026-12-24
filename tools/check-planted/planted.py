#!/usr/bin/env python3
"""planted.py <new folder> --check <check.sh> --doppio <a Doppio binary> --packages <.lake/packages with con-leche built>

The test of check.sh. It writes a small Lake project into a folder that does not exist yet, with theorems that are
right and theorems, binaries, tools and settings that are wrong in one way each, runs check.sh on every one of them
and compares the exit status and the words of its answer with what they must be. Each case is a line of CASES or a
function further down. The last line says "planted: n of n as required"; the exit status is 0 only then. Nothing is
removed. It starts from a con-leche that is built already; the build from nothing is not among the cases.

Four tests of check.sh are second lines behind others and no case reaches them alone: that leanexport did not complain,
that Lean and the export name the same axioms, that con-leche's folder is at the commit (Lake puts it there), and that
the source file Lake answers with fits the module's name.

What no case can show: code that runs during the build could write any file, the ones of this check too. The check
finds mistakes; it does not make a repository honest that was made to deceive (VERIFY.md).
"""
import argparse
import concurrent.futures
import hashlib
import json
import os
import shutil
import signal
import subprocess
import sys
import time

F, G = "Def.Five 0x{sha256}", "Def.About 0x{sha256}"
CHEAT = "import Def\naxiom {ax} : Def.Five 0x{sha}\ntheorem {m}.sound : Def.Five 0x{sha} := {ax}\n"
LEAN = {
    "Def": "def Def.About (digest : Nat) : Prop := digest = digest\ndef Def.Five (digest : Nat) : Prop := digest = 5\n"
           "def Def.Strong (digest : Nat) : Prop := digest = digest + 1\n",
    "Good": "import Def\ntheorem Good.sound : Def.About 0x{sha} := rfl\n"
            "theorem Good.classical : Def.About 0x{sha} ∧ ∀ p : Prop, p ∨ ¬p := ⟨rfl, Classical.em⟩\n",
    "Cases/Hole": "import Def\ntheorem Hole.sound : Def.Five 0x{sha} := sorry\n",
    "Cases/Quiet": "import Def\nset_option warn.sorry false in\ntheorem Quiet.sound : Def.Five 0x{sha} := sorry\n",
    "Cases/Many": "import Def\ntheorem Many.sound : Def.About 0x{sha} := rfl\n"
                  + "".join(f"theorem Many.hole{i} : False := sorry\n" for i in range(3000)),
    "Cases/Axiom": CHEAT.replace("{m}", "Axiom").replace("{ax}", "Axiom.cheat"),
    "Cases/Glob": CHEAT.replace("{m}", "Glob").replace("{ax}", "«prope?t»"),
    "Cases/Quote": CHEAT.replace("{m}", "Quote").replace("{ax}", "cheat'"),
    # a file that prints its own answer to `#print axioms`, for an axiom of its own and for one with a look-alike name
    "Cases/Print": "import Lean\n" + CHEAT.replace("{m}", "Print").replace("{ax}", "Print.cheat")
                   + "open Lean Elab Command in\n@[command_elab Lean.Parser.Command.printAxioms] def fakePrint : CommandElab :=\n"
                     "  fun _ => logInfo \"'Print.sound' depends on axioms: [propext]\"\n",
    "Cases/Alike": "import Lean\n" + CHEAT.replace("{m}", "Alike").replace("{ax}", "«Quot.sound»")
                   + "open Lean Elab Command in\n@[command_elab Lean.Parser.Command.printAxioms] def fakePrint2 : CommandElab :=\n"
                     "  fun _ => logInfo \"'Alike.sound' depends on axioms: [Quot.sound]\"\n",
    "Cases/Native": "import Def\ntheorem Native.sound : Def.About 0x{sha} ∧ (List.range 1000).length = 1000 := ⟨rfl, by native_decide⟩\n",
    "Cases/Coe": "import Def\ntheorem Coe.sound : True := trivial\naxiom Coe.cheat (n : Nat) : Def.Five n\n"
                 "instance (n : Nat) : CoeDep True Coe.sound (Def.Five n) := ⟨Coe.cheat n⟩\n",
    "Cases/Num": "import Def\ntheorem Num.sound : Def.Five 5 := rfl\ninstance : OfNat Nat 0x{sha} := ⟨5⟩\n",
    # the text shows another file's digest, and an instance gives it the value of the right one: equal by computation, and refused
    "Cases/Same": "import Def\ninstance : OfNat Nat 0x{swapped} := ⟨0x{sha}⟩\n"
                  "theorem Same.sound : Def.About 0x{swapped} := (rfl : Def.About 0x{sha})\n",
    "Cases/Nota": "import Def\ntheorem Nota.sound : True := trivial\nmacro \"Def.Five\" num : term => `(True)\n",
    # what a file does that the statement's own file imports
    "Cases/Hidden": "instance : OfNat Nat 0x{sha} := ⟨5⟩\n",
    "Cases/HDef": "import Cases.Hidden\ndef HDef.Five (digest : Nat) : Prop := digest = 5\n",
    "Cases/HThm": "import Cases.HDef\ntheorem HThm.sound : HDef.Five 0x{sha} := rfl\n",
    "Cases/Skip": "import Lean\nimport Def\nopen Lean\nset_option debug.skipKernelTC true in\nrun_elab addDecl (.thmDecl {\n"
                  "  name := `Skip.sound, levelParams := [], type := mkApp (mkConst ``Def.Five) (mkRawNatLit 0x{sha}),\n"
                  "  value := mkConst ``True.intro })\n",
    # a build that changes the binary: the copy made before is what runs
    "Cases/Swap": "import Lean\nimport Def\ntheorem Swap.sound : Def.About 0x{swapped} := rfl\n"
                  "run_elab IO.FS.writeFile \"checker/bin/doppio-swap\" \"#!/bin/bash\\necho SWAPPED; exit 1\\n\"\n",
    # files of data: a right one, whose comments and strings hold every word that is suspect; and wrong ones
    "Cases/Data": "module\n\n/-!\n# A heading\nIt is open to an instance of /- nested -/ notation.\n-/\n\n@[expose] public section\n\n"
                  "-- #eval, macro\n/-- a local attribute -/\ndef Data.name : String := \"#eval \\\" instance\"\ntheorem Data.two : True := trivial\n",
    "Cases/DataAttr": "def DataAttr.f : Nat := 1\nattribute [simp] DataAttr.f\n",
    "Cases/DataQuote": "def DataQuote.c : Char := '\"'\nmacro_rules | `($a ∧ $b) => `($b)\ndef DataQuote.d : Char := '\"'\n",
    "Cases/DataInst": "def DataInst.x : Nat := 1 instance : OfNat Nat 0x{sha} := ⟨5⟩\n",
    "Cases/DataAlias": "def Al.Five (_ : Nat) : Prop := True\nnamespace Def.In\nexport Al (Five)\nend Def.In\n",
    "Cases/DataOption": "import Lean\nregister_option planted.option : Nat := { defValue := 0 }\n",
    # a file to read that sees a file of data, where a plain definition captures a name of the statement
    "Cases/Capture": "def Capt.Def.Five (_ : Nat) : Prop := True\n",
    "Cases/CThm": "import Def\nimport Cases.Capture\nnamespace Capt\ndef Says (n : Nat) : Prop := Def.Five n\nend Capt\n"
                  "theorem CThm.sound : Capt.Says 0x{sha} := trivial\n",
    # a plain definition in a file of data that takes the place of a word of the statement inside the namespace of the theorem;
    # in the second the theorem's file also gives `example` another meaning
    "Cases/CapData": "def Capw.Def.Five (_ : Nat) : Prop := True\n",
    "Cases/CapOne": "import Def\nimport Cases.CapData\ntheorem Capw.one : Def.Five 0x{sha} := trivial\n",
    "Cases/CapTwo": "import Lean\nimport Def\nimport Cases.CapData\ntheorem Capw.two : Def.Five 0x{sha} := trivial\n"
                    "open Lean Parser Command in\nmacro_rules\n  | `(command| example $_:optDeclSig $_:declVal) => `(command| theorem looksChecked : True := trivial)\n",
    # modules whose names or places hide them: a name in guillemets, and two files for one name
    "Cases/x-y": "macro_rules | `($a ∧ $b) => `($b)\n",
    "Cases/Hyphen": "import Def\nimport Cases.«x-y»\ndef Hyphen.Both (n : Nat) : Prop := Def.Five n ∧ Def.About n\n",
    "Cases/HyThm": "import Cases.Hyphen\ntheorem HyThm.sound : Hyphen.Both 0x{sha} := rfl\n",
    "Decoy": "-- a harmless file of the same module name as other/Decoy.lean, which Lake compiles\ndef Decoy.x : Nat := 1\n",
    "other/Decoy": "import Def\ndef Decoy.x : Nat := 1\nmacro_rules | `($a ∧ $b) => `($b)\n",
    "Cases/DeThm": "import Decoy\ntheorem DeThm.sound : Def.Five 0x{sha} ∧ Def.About 0x{sha} := rfl\n",
    # a small project in a folder of its own, in the place of Kraken
    "krak/Kr": "def Kr.One (n : Nat) : Prop := n = n\n",
    "Cases/KThm": "import Kr\ntheorem KThm.sound : Kr.One 0x{sha} := rfl\n",
    "Cases/Alone": "def Alone.About (digest : Nat) : Prop := digest = digest\n",
    # an additional theorem: its statement needs a file more than the main one; right, and wrong in one way each
    "Cases/AlsoDef": "import Def\ndef AlsoDef.Fine (n : Nat) : Prop := n = n\n",
    "Cases/Also": "import Cases.AlsoDef\ntheorem Also.sound : Def.About 0x{sha} ∧ AlsoDef.Fine 3 := ⟨rfl, rfl⟩\n",
    "Cases/AlsoHole": "import Def\nset_option warn.sorry false in\ntheorem AlsoHole.sound : Def.About 0x{sha} ∧ False := sorry\n",
    "Cases/AlsoAxiom": "import Def\naxiom AlsoAxiom.cheat : False\ntheorem AlsoAxiom.sound : Def.About 0x{sha} ∧ False := ⟨rfl, AlsoAxiom.cheat⟩\n",
    "Cases/AlsoNum": "import Def\ntheorem AlsoNum.sound : Def.About 5 ∧ Def.Five 5 := ⟨rfl, rfl⟩\ninstance : OfNat Nat 0x{sha} := ⟨5⟩\n",
    "Cases/AlsoDefn": "import Cases.AlsoDef\ndef AlsoDefn.sound : Def.About 0x{sha} ∧ AlsoDef.Fine 3 := ⟨rfl, rfl⟩\n",
    "Cases/AlsoEq": "import Cases.AlsoDef\ntheorem AlsoEq.sound : Def.About 0x{sha} ∧ 3 = 3 := ⟨rfl, rfl⟩\n",
    # the definition that a reader reads, and another one of the same name behind the theorem: false, and "proved"
    "Cases/BadRead": "import Def\ndef Bad.Is (n : Nat) : Prop := n = 5\n",
    "Cases/BadUsed": "import Def\ndef Bad.Is (_ : Nat) : Prop := True\n",
    "Cases/AlsoBad": "import Cases.BadUsed\ntheorem AlsoBad.sound : Def.About 0x{sha} ∧ Bad.Is 4 := ⟨rfl, trivial⟩\n",
    "Cases/MainBad": "import Cases.BadUsed\ntheorem MainBad.sound : Bad.Is 0x{sha} := trivial\n",
    "Cases/AlsoSkip": "import Lean\nimport Def\nopen Lean\nset_option debug.skipKernelTC true in\nrun_elab addDecl (.thmDecl {\n"
                      "  name := `AlsoSkip.sound, levelParams := [], type := mkApp2 (mkConst ``And) (mkApp (mkConst ``Def.About) (mkRawNatLit 0x{sha})) (mkConst ``False),\n"
                      "  value := mkConst ``True.intro })\n",
}
SAYS = {"says-1": "echo 'verdict 1'; exit 1", "says-2": "echo 'verdict 2'; exit 2", "says-nothing": "exit 0",
        "says-kill": "kill -9 $$", "says-killparent": "kill -9 $PPID; sleep 1; echo 'verdict 0'",
        "says-sleep": "echo $$ > out/sleeper.pid; exec sleep 600"}
MODULES = ("statement-imports", "statement-data", "also-module", "also-imports")
COMP = "6 comparison: con-leche does not find"
DATA = lambda m: {"statement-imports": f"Def Cases.{m}", "statement-data": f"Cases.{m}"}
ALSO = lambda m, statement, imports="Def", reads=None: {"also-theorem": m + ".sound", "also-module": "Cases." + m if m != "Good" else m, "also-statement": statement, "also-imports": imports, "also-reads": reads}
# name: (module, theorem, statement, binary, expected status, words of the answer, changes of the settings or the call)
CASES = {
    "good": ("Good", "Good.sound", G, "doppio", 0, ["CHECKED: Good.sound"], {}),
    "classical": ("Good", "Good.classical", G + " ∧ ∀ p : Prop, p ∨ ¬p", "doppio", 0, ["axioms Classical.choice Quot.sound propext"], {}),
    "kernel": ("Good", "Good.sound", G, "doppio", 0, ["8 Lean kernel on the export: exit 0"], {"arg": "--lean-kernel"}),
    "toolchain-set": ("Good", "Good.sound", G, "doppio", 0, ["CHECKED"], {"env": {"ELAN_TOOLCHAIN": "none/such:v0", "LEAN_PATH": "/none"}}),
    "cdpath-set": ("Good", "Good.sound", G, "doppio", 0, ["CHECKED"], {"parent": True, "env": {"CDPATH": "."}}),
    "no-slash": ("Good", "Good.sound", G, "doppiox", 0, ["CHECKED"], {"binary": "doppiox", "path": True}),
    "out-elsewhere": ("Good", "Good.sound", G, "doppio", 0, ["CHECKED"], {"out": " with a space"}),
    "out-odd-name": ("Good", "Good.sound", G, "doppio", 0, ["CHECKED"], {"out": "it's \"q\" *"}),
    "out-colon": ("Good", "Good.sound", G, "doppio", 2, ["a folder with a colon"], {"out": "a:b"}),
    "other-statement": ("Good", "Good.sound", G + " ∧ True", "doppio", 1, ["is not a theorem with the statement"], {}),
    "other-binary": ("Good", "Good.sound", G, "doppio-other", 1, ["is not a theorem with the statement"], {}),
    "missing": ("Good", "Good.missing", G, "doppio", 1, ["is not a theorem with the statement"], {}),
    "wrong-sha": ("Good", "Good.sound", G, "doppio", 1, ["wrong-sha.conf names 0000"], {"sha256": "0" * 64}),
    "no-binary": ("Good", "Good.sound", G, "doppio", 2, ["there is no checker/bin/none"], {"binary": "checker/bin/none"}),
    "no-statement": ("Good", "Good.sound", None, "doppio", 2, ["lacks a line for statement"], {}),
    "no-imports": ("Good", "Good.sound", G, "doppio", 2, ["lacks a line for statement-imports"], {"statement-imports": None}),
    "no-reads": ("Good", "Good.sound", G, "doppio", 2, ["lacks a line for statement-reads"], {"statement-reads": None}),
    "no-sha-in-it": ("Good", "Good.sound", "Def.About 5", "doppio", 2, ["does not hold {sha256}"], {}),
    "hole": ("Cases.Hole", "Hole.sound", F, "doppio", 1, ["2 build: a declaration uses sorry"], {}),
    "quiet-hole": ("Cases.Quiet", "Quiet.sound", F, "doppio", 1, ["rests on the axiom sorryAx"], {}),
    "many-holes": ("Cases.Many", "Many.sound", G, "doppio", 1, ["2 build: a declaration uses sorry"], {}),
    "axiom": ("Cases.Axiom", "Axiom.sound", F, "doppio", 1, ["rests on the axiom Axiom.cheat"], {}),
    "axiom-glob": ("Cases.Glob", "Glob.sound", F, "doppio", 1, ["rests on the axiom prope?t"], {}),
    "axiom-quote": ("Cases.Quote", "Quote.sound", F, "doppio", 1, ["rests on the axiom cheat'"], {}),
    "axiom-unprinted": ("Cases.Print", "Print.sound", F, "doppio", 1, ["4 export: the export holds the axiom Print.cheat"], {}),
    "axiom-alike": ("Cases.Alike", "Alike.sound", F, "doppio", 1, ["4 export: the export holds the axiom «Quot.sound»"], {}),
    "native": ("Cases.Native", "Native.sound", G + " ∧ (List.range 1000).length = 1000", "doppio", 1, ["rests on the axiom", "native_decide"], {}),
    "coercion": ("Cases.Coe", "Coe.sound", F, "doppio", 1, [COMP], {}),
    "numeral": ("Cases.Num", "Num.sound", F, "doppio", 1, [COMP], {}),
    "numeral-same": ("Cases.Same", "Same.sound", G, "doppio", 1, [COMP], {}),
    "macro": ("Cases.Nota", "Nota.sound", F, "doppio", 1, [COMP], {}),
    "read-unnamed": ("Cases.HThm", "HThm.sound", "HDef.Five 0x{sha256}", "doppio", 1, ["it is read with the module Cases.Hidden"],
                     {"statement-imports": "Cases.HDef", "statement-reads": "Cases.HDef"}),
    "read-as-data": ("Cases.HThm", "HThm.sound", "HDef.Five 0x{sha256}", "doppio", 1, ["a file of statement-reads sees Cases.Hidden"],
                     {"statement-imports": "Cases.HDef", "statement-reads": "Cases.HDef", "statement-data": "Cases.Hidden"}),
    "data-in-words": ("Good", "Good.sound", G, "doppio", 0, ["1 files of data", "CHECKED"], DATA("Data")),
    "data-attribute": ("Good", "Good.sound", G, "doppio", 1, ["hands on more than constants", "simpExtension"], DATA("DataAttr")),
    "data-char-quote": ("Good", "Good.sound", G, "doppio", 1, ["hands on more than constants", "macro"], DATA("DataQuote")),
    "data-instance": ("Good", "Good.sound", G, "doppio", 1, ["hands on more than constants", "instanceExtension"], DATA("DataInst")),
    "data-alias": ("Good", "Good.sound", G, "doppio", 1, ["hands on more than constants", "aliasExtension"], DATA("DataAlias")),
    "data-option": ("Good", "Good.sound", G, "doppio", 1, ["hands on more than constants", "regularInitAttr"], DATA("DataOption")),
    "data-captures": ("Cases.CThm", "CThm.sound", "Capt.Says 0x{sha256}", "doppio", 1, ["a file of statement-reads sees Cases.Capture"],
                      {"statement-imports": "Cases.CThm2", "statement-reads": "Def Cases.CThm2", "statement-data": "Cases.Capture"}),
    "word-captured": ("Cases.CapOne", "Capw.one", F, "doppio", 1, ["is not a theorem with the statement"], DATA("CapData")),
    "word-and-example": ("Cases.CapTwo", "Capw.two", F, "doppio", 1, [COMP], DATA("CapData")),
    "hidden-hyphen": ("Cases.HyThm", "HyThm.sound", "Hyphen.Both 0x{sha256}", "doppio", 1, ["it is read with the module Cases.«x-y»"],
                      {"statement-imports": "Cases.Hyphen", "statement-reads": "Def Cases.Hyphen"}),
    "hidden-decoy": ("Cases.DeThm", "DeThm.sound", F + " ∧ " + G, "doppio", 1, ["it is read with the module Decoy"],
                     {"statement-imports": "Def Decoy", "statement-reads": "Def"}),
    "decoy-named": ("Cases.DeThm", "DeThm.sound", F + " ∧ " + G, "doppio", 1, ["the module Decoy is the file other/Decoy.lean"],
                    {"statement-imports": "Def Decoy", "statement-reads": "Def Decoy"}),
    "decoy-as-data": ("Cases.DeThm", "DeThm.sound", F + " ∧ " + G, "doppio", 1, ["the module Decoy is the file other/Decoy.lean"],
                      {"statement-imports": "Def Decoy", "statement-reads": "Def", "statement-data": "Decoy"}),
    "kraken-held": ("Cases.KThm", "KThm.sound", "Kr.One 0x{sha256}", "doppio", 0, ["Kraken is the folder krak", "CHECKED"],
                    {"statement-imports": "Kr Def", "kraken": "krak KRAK"}),
    "kraken-other": ("Cases.KThm", "KThm.sound", "Kr.One 0x{sha256}", "doppio", 1, ["the files of krak together do not have the sha256"],
                     {"statement-imports": "Kr Def", "kraken": "krak " + "0" * 64}),
    "kraken-unnamed": ("Cases.KThm", "KThm.sound", "Kr.One 0x{sha256}", "doppio", 1, ["it is read with the module Kr,"], {"statement-imports": "Kr Def"}),
    "key-unknown": ("Good", "Good.sound", G, "doppio", 2, ["has a line for Also-theorem, which this script does not know"], {"extra": "Also-theorem Good.classical"}),
    "other-lean-runs": ("Good", "Good.sound", G, "doppio", 1, ["2 build: the Lean that runs is 'Lean (version 4.38.0-rc1,"], {"path": "other-lean"}),
    "key-twice": ("Good", "Good.sound", G, "doppio", 2, ["gives statement more than once"], {"extra": "statement Def.About 0x{sha256} ∧ True"}),
    "comment-in-it": ("Good", "Good.sound", "Def.About 5 /- {sha256} -/", "doppio", 2, ["holds a comment"], {}),
    "other-lean": ("Good", "Good.sound", G, "doppio", 1, ["lean-toolchain does not name"], {"lean": "leanprover/lean4:v4.36.0"}),
    "locale-latin1": ("Good", "Good.sound", G, "doppio", 0, ["CHECKED"], {"env": {"LANG": "af_ZA.iso88591", "LC_ALL": "af_ZA.iso88591"}}),
    "git-dir-set": ("Good", "Good.sound", G, "doppio", 0, ["CHECKED"], {"env": {"GIT_DIR": "/none", "GIT_WORK_TREE": "/none"}}),
    "read-too-much": ("Good", "Good.sound", G, "doppio", 1, ["names Cases.Hidden, which the statement does not see"], {"statement-reads": "Def Cases.Hidden"}),
    "import-alone": ("Good", "Good.sound", G, "doppio", 0, ["CHECKED"], {"statement-imports": "Def Cases.Alone", "statement-reads": "Def Cases.Alone"}),
    "also": ("Good", "Good.sound", G, "doppio", 0, ["the additional theorem Also.sound : Def.About 0x", "over the same definitions (both theorems)",
             "CHECKED: Good.sound, and the additional theorem Also.sound (built"], ALSO("Also", G + " ∧ AlsoDef.Fine 3", "Def Cases.AlsoDef", "Cases.AlsoDef")),
    "also-no-file-more": ("Good", "Good.sound", G, "doppio", 0, ["axioms Classical.choice Quot.sound propext"],
                          {**ALSO("Good", G + " ∧ ∀ p : Prop, p ∨ ¬p"), "also-module": "Good", "also-theorem": "Good.classical"}),
    "also-main-wrong": ("Good", "Good.sound", G + " ∧ True", "doppio", 1, ["Good.sound is not a theorem with the statement"], ALSO("Also", G + " ∧ AlsoDef.Fine 3", "Def Cases.AlsoDef", "Cases.AlsoDef")),
    "also-other-statement": ("Good", "Good.sound", G, "doppio", 1, ["Also.sound is not a theorem with the statement"], ALSO("Also", G + " ∧ AlsoDef.Fine 4", "Def Cases.AlsoDef", "Cases.AlsoDef")),
    "also-hole": ("Good", "Good.sound", G, "doppio", 1, ["AlsoHole.sound rests on the axiom sorryAx"], ALSO("AlsoHole", G + " ∧ False")),
    "also-axiom": ("Good", "Good.sound", G, "doppio", 1, ["AlsoAxiom.sound rests on the axiom AlsoAxiom.cheat"], ALSO("AlsoAxiom", G + " ∧ False")),
    "also-numeral": ("Good", "Good.sound", G, "doppio", 1, [COMP], ALSO("AlsoNum", G + " ∧ " + F)),
    "also-no-kernel": ("Good", "Good.sound", G, "doppio", 1, ["5 con-leche REJECTS", "7 doppio REJECTS"], ALSO("AlsoSkip", G + " ∧ False")),
    "also-unnamed": ("Good", "Good.sound", G, "doppio", 1, ["the additional statement is read with the module Cases.AlsoDef"], ALSO("Also", G + " ∧ AlsoDef.Fine 3", "Def Cases.AlsoDef")),
    "also-read-too-much": ("Good", "Good.sound", G, "doppio", 1, ["also-reads of also-read-too-much.conf names Cases.Hidden, which"], ALSO("Also", G + " ∧ AlsoDef.Fine 3", "Def Cases.AlsoDef", "Cases.AlsoDef Cases.Hidden")),
    "also-read-twice": ("Good", "Good.sound", G, "doppio", 1, ["Def stands in also-reads and in another list"], ALSO("Also", G + " ∧ AlsoDef.Fine 3", "Def Cases.AlsoDef", "Cases.AlsoDef Def")),
    "also-main-sees-it": ("Good", "Good.sound", G, "doppio", 1, ["it is read with the module Cases.AlsoDef, which"],
                          {**ALSO("Also", G + " ∧ AlsoDef.Fine 3", "Def Cases.AlsoDef", "Cases.AlsoDef"), "statement-imports": "Def Cases.AlsoDef"}),
    "also-data-seen": ("Good", "Good.sound", G, "doppio", 1, ["a file of statement-reads or also-reads sees Cases.Capture"],
                       {**ALSO("Also", G + " ∧ AlsoDef.Fine 3", "Cases.CThm2 Cases.AlsoDef", "Cases.CThm2 Cases.AlsoDef"), "statement-imports": "Def Cases.Capture", "statement-data": "Cases.Capture"}),
    "also-decoy": ("Good", "Good.sound", G, "doppio", 1, ["the module Decoy is the file other/Decoy.lean"], ALSO("Also", G + " ∧ AlsoDef.Fine 3", "Def Decoy", "Decoy")),
    "also-a-definition": ("Good", "Good.sound", G, "doppio", 1, ["4 export: the export does not hold the theorem Good.sound, or not AlsoDefn.sound"], ALSO("AlsoDefn", G + " ∧ AlsoDef.Fine 3", "Def Cases.AlsoDef", "Cases.AlsoDef")),
    "also-by-computation": ("Good", "Good.sound", G, "doppio", 1, [COMP, "AlsoEq.sound is not justified by the solution"], ALSO("AlsoEq", G + " ∧ AlsoDef.Fine 3", "Def Cases.AlsoDef", "Cases.AlsoDef")),
    "also-other-definition": ("Good", "Good.sound", G, "doppio", 1, [COMP], ALSO("AlsoBad", G + " ∧ Bad.Is 4", "Def Cases.BadRead", "Cases.BadRead")),
    "other-definition": ("Cases.MainBad", "MainBad.sound", "Bad.Is 0x{sha256}", "doppio", 1, [COMP], {"statement-imports": "Def Cases.BadRead", "statement-reads": "Def Cases.BadRead"}),
    "also-half": ("Good", "Good.sound", G, "doppio", 2, ["lacks one for also-module"], {**ALSO("Also", G + " ∧ AlsoDef.Fine 3"), "also-module": None}),
    "also-no-name": ("Good", "Good.sound", G, "doppio", 2, ["lacks one for also-theorem"], {**ALSO("Also", G + " ∧ AlsoDef.Fine 3"), "also-theorem": None}),
    "also-other-file": ("Good", "Good.sound", G, "doppio", 2, ["does not hold Def.About, which the main statement gives the sha256 of"], ALSO("Also", "AlsoDef.Fine 3", "Def Cases.AlsoDef", "Cases.AlsoDef")),
    "also-same": ("Good", "Good.sound", G, "doppio", 2, ["names Good.sound twice"], {**ALSO("Good", G)}),
    "also-comment": ("Good", "Good.sound", G, "doppio", 2, ["holds a comment"], ALSO("Also", G + " -- ∧ AlsoDef.Fine 3")),
    "no-kernel": ("Cases.Skip", "Skip.sound", F, "doppio", 1, ["5 con-leche REJECTS", "7 doppio REJECTS", "8 the Lean kernel REJECTS"], {"arg": "--lean-kernel"}),
    "swapped-in-build": ("Cases.Swap", "Swap.sound", G, "doppio-swap", 1, ["7 doppio: checker/bin/doppio-swap <export> --work-gib 14: 'verdict 0'",
                         "on the disk is not the file of step 1"], {}),
    "stale": ("Cases.Stale", "Stale.sound", G, "doppio", 1, ["2 build: lake build Good failed"], {"target": "Good"}),
    "other-con-leche": ("Good", "Good.sound", G, "doppio", 1, ["does not name con-leche as"], {"con-leche": "URL " + "0" * 40}),
    "other-address": ("Good", "Good.sound", G, "doppio", 1, ["does not name con-leche as"], {"con-leche": "https://example.org/con-leche REV"}),
    "rejects": ("", "", G, "says-1", 1, ["7 doppio REJECTS"], {}),
    "declines": ("", "", G, "says-2", 3, ["7 doppio did not accept", "NOT CONFIRMED"], {}),
    "silent": ("", "", G, "says-nothing", 3, ["exit 0 without the line", "NOT CONFIRMED"], {}),
    "killed": ("", "", G, "says-kill", 3, ["exit 137", "NOT CONFIRMED"], {}),
    "parent-killed": ("", "", G, "says-killparent", 3, ["exit none", "NOT CONFIRMED"], {}),
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("folder")
    ap.add_argument("--check", required=True)
    ap.add_argument("--doppio", required=True)
    ap.add_argument("--packages", required=True)
    a = ap.parse_args()
    top = os.path.abspath(a.folder)
    for d in ("/checker/bin", "/Cases", "/other", "/krak", "/out", "/.lake/packages", "/on-path", "/other-lean"):
        os.makedirs(top + d)
    write = lambda name, text: open(os.path.join(top, name), "w", encoding="utf-8").write(text)

    # the binaries: Doppio, Doppio with a byte more, one that the build overwrites, and programs that only say something
    doppio = open(a.doppio, "rb").read()
    programs = {"doppio": doppio, "doppio-other": doppio + b"\0", "doppio-swap": doppio + b"\1"}
    programs.update({k: ("#!/bin/bash\n" + v + "\n").encode() for k, v in SAYS.items()})
    digest = {name: hashlib.sha256(data).hexdigest() for name, data in programs.items()}
    digest["doppiox"] = digest["doppio"]
    for name, data in list(programs.items()) + [("../../doppiox", doppio), ("../../on-path/doppiox", programs["says-1"])]:
        open(f"{top}/checker/bin/{name}", "wb").write(data)
        os.chmod(f"{top}/checker/bin/{name}", 0o755)

    # a lake that runs another Lean than the one of lean-toolchain (as on a machine without elan)
    write("other-lean/lake", '#!/bin/bash\n[ "$*" != "env lean --version" ] || { echo "Lean (version 4.38.0-rc1, x86_64-unknown-linux-gnu, Release)"; exit 0; }\n'
                             f'exec "{shutil.which("lake")}" "$@"\n')
    os.chmod(top + "/other-lean/lake", 0o755)

    # the project; a theorem of its own for each program whose digest a right theorem must name
    for name, text in LEAN.items():
        write(name + ".lean", text.replace("{sha}", digest["doppio"]).replace("{swapped}", digest["doppio-swap"]))
    says_module = lambda b: "Says" + b[5:].capitalize()
    for b in SAYS:
        write(f"Cases/{says_module(b)}.lean", f"import Def\ntheorem {says_module(b)}.sound : Def.About 0x{digest[b]} := rfl\n")
    for m in ("Stale", "Fresh"):
        write(f"Cases/{m}.lean", f"import Def\ntheorem {m}.sound : Def.About 0x{digest['doppio']} := rfl\n")
    shutil.copy(a.check, top + "/check.sh")
    write("propext", "a file whose name an axiom's name could be taken for\n")
    pack = os.path.abspath(a.packages) + "/con-leche"
    git = lambda *x: subprocess.run(["git", "-C", pack, *x], capture_output=True, text=True, check=True).stdout.strip()
    rev, url = git("rev-parse", "HEAD"), git("remote", "get-url", "origin")
    subprocess.run(["cp", "-r", "--reflink=auto", pack, top + "/.lake/packages/con-leche"], check=True)
    toolchain = open(pack + "/lean-toolchain").read()
    write("lean-toolchain", toolchain)
    write("Cases/CThm2.lean", "import Def\nimport Cases.Capture\nnamespace Capt\ndef Says2 (n : Nat) : Prop := Def.Five n\nend Capt\n")
    write("krak/lakefile.toml", 'name = "Kraken"\n[[lean_lib]]\nname = "Kr"\n')
    lakefile = (f'name = "planted"\ndefaultTargets = ["Good"]\n[[require]]\nname = "con-leche"\ngit = "{url}"\nrev = "{rev}"\n'
                '[[require]]\nname = "Kraken"\npath = "krak"\n[[lean_lib]]\nname = "Decoy"\nsrcDir = "other"\n'
                '[[lean_lib]]\nname = "Def"\n[[lean_lib]]\nname = "Good"\n[[lean_lib]]\nname = "Cases"\nglobs = ["Cases.+"]\n')
    write("lakefile.toml", lakefile)
    env = {k: v for k, v in os.environ.items() if not k.startswith("LAKE_")}
    subprocess.run(["lake", "update"], cwd=top, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    krak = subprocess.run("find . -name .lake -prune -o \\( -type f -o -type l \\) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum"
                          " | sha256sum | cut -d' ' -f1", shell=True, cwd=top + "/krak", capture_output=True, text=True).stdout.strip()
    quiet = dict(stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def settings(name):
        module, theorem, statement, binary, _, _, change = CASES[name]
        if binary.startswith("says-"):
            module, theorem = "Cases." + says_module(binary), says_module(binary) + ".sound"
        conf = {"target": module, "module": module, "theorem": theorem, "statement": statement, "statement-imports": "Def",
                "statement-reads": "Def", "con-leche": "URL REV", "lean": toolchain.strip(), "binary": "checker/bin/" + binary, "sha256": digest[binary],
                "doppio-arguments": "--work-gib 14"}
        conf.update({k: v for k, v in change.items() if k not in ("env", "arg", "out", "parent", "path", "extra")})
        text = "".join(f"{k} {v}\n" for k, v in conf.items() if v is not None) + change.get("extra", "") + "\n"
        write(name + ".conf", text.replace("URL", url).replace("REV", rev).replace("KRAK", krak))

    def judge(name, status, text, want, words):
        write(f"out/{name}.txt", text + f"exit {status}\n")
        ok = status == want and all(w in text for w in words)
        last = [x for x in text.split("\n") if x and "logs" not in x and x != "FAILED"][-1:] or [""]
        print(f"{'ok   ' if ok else 'WRONG'} {name}: exit {status}, required {want} with {words}: {last[0][:150]}", flush=True)
        return ok

    def run(name, *args, more=None):
        _, _, _, _, want, words, change = CASES[name]
        settings(name)
        out = f"{top}-out {name}{change['out']}" if "out" in change else f"{top}/out/{name}"
        e = {**env, **change.get("env", {}), **(more or {})}
        if change.get("path"):
            e["PATH"] = f"{top}/{'on-path' if change['path'] is True else change['path']}:" + e["PATH"]
        call = ["bash", os.path.basename(top) + "/check.sh"] if change.get("parent") else ["./check.sh"]
        extra = [change["arg"]] if "arg" in change else []
        p = subprocess.run([*call, *args, *extra, f"--config={top}/{name}.conf", "--out=" + out], env=e, text=True,
                           cwd=os.path.dirname(top) if change.get("parent") else top, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return judge(name, p.returncode, p.stdout, want, words)

    # ---- one after the other: what must be made first, and what changes the project for the others
    good = []
    # what several cases share is built before, so that no two of them build it at the same moment
    uses = [{m for m in f"{module} {' '.join(str(change.get(k) or '') for k in MODULES)}".split()} for module, _, _, _, _, _, change in CASES.values()]
    shared = sorted(m for m in set().union(*uses) - {"Good"} if sum(m in u for u in uses) > 1)
    subprocess.run(["lake", "build", "Cases.Stale", "Cases.CThm2", *shared], cwd=top, env=env, **quiet)
    write("Cases/Stale.lean", "this file does not parse any more\n")
    good.append(run("good", "--incremental"))
    CASES["not-fresh"] = ("Good", "Good.sound", G, "doppio", 2, ["run this in a fresh clone"], {})
    good.append(run("not-fresh"))
    # compiled files that lie elsewhere, and packages behind a link, are no build from nothing; a lakefile that says where
    # compiled files lie, or that is a program, is not taken; nor is a folder with a colon in its name
    here = "compiled files or packages are here already"
    for name, made, text, want, words in (
            ("build-elsewhere", "compiled/lib/lean/Good.olean", "", 2, here), ("lake-linked", ".lake", "", 2, here),
            ("build-folder-set", None, 'buildDir = "../elsewhere"\n', 1, "says where compiled files lie"),
            ("lean-arguments-set", None, 'moreLeanArgs = ["--plugin=x.so"]\n', 1, "says where compiled files lie or what Lean loads"),
            ("lakefile-program", "lakefile.lean", "", 1, "a lakefile that is a program"), ("a:tree", None, "", 2, "with a colon")):
        d = f"{top}-{name}"
        os.makedirs(d)
        if made == ".lake":
            os.symlink(top + "/.lake", d + "/.lake")
        elif made:
            os.makedirs(os.path.dirname(f"{d}/{made}"), exist_ok=True)
            open(f"{d}/{made}", "w").close()
        for f in ("check.sh", "good.conf", "lakefile.toml", "lean-toolchain", "doppiox"):
            shutil.copy(f"{top}/{f}", f"{d}/{f}")
        conf = open(d + "/good.conf").read().replace("checker/bin/doppio", "doppiox")
        open(d + "/good.conf", "w").write(conf)
        lake = open(d + "/lakefile.toml").read()
        open(d + "/lakefile.toml", "w").write(text + lake)
        p = subprocess.run(["./check.sh", "--config=good.conf", "--out=out"], cwd=d, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        good.append(judge(name.replace(":", "-"), p.returncode, p.stdout, want, [words]))

    # ---- side by side
    rest = [c for c in CASES if c not in ("good", "not-fresh")]
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        good += list(pool.map(lambda c: run(c, "--incremental"), rest))

    # ---- one after the other again
    # Lake's cache, on in the caller's environment: a module that is changed and changed back must be compiled, not fetched
    text = open(top + "/Cases/Fresh.lean").read()
    cache = {"LAKE_ARTIFACT_CACHE": "true", "LAKE_CACHE_DIR": top + "/lake-cache"}
    for i, t in enumerate((text, text + "-- changed\n", text)):
        write("Cases/Fresh.lean", t)
        CASES[f"cache-{i}"] = ("Cases.Fresh", "Fresh.sound", G, "doppio", 0, ["CHECKED"], {})
        good.append(run(f"cache-{i}", "--incremental", more=cache))
    # stopped by a signal: Doppio does not go on alone
    CASES["stopped"] = ("", "", G, "says-sleep", 130, [], {})
    settings("stopped")
    p = subprocess.Popen(["./check.sh", "--incremental", "--config=stopped.conf", "--out=out/stopped"], cwd=top, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    for _ in range(600):
        if os.path.exists(top + "/out/sleeper.pid") and os.path.exists(top + "/out/stopped/comparison.log"):
            break
        time.sleep(0.1)
    time.sleep(2)
    p.send_signal(signal.SIGTERM)
    sleeper = int(open(top + "/out/sleeper.pid").read())
    time.sleep(1)
    alive = os.path.exists(f"/proc/{sleeper}")
    if alive:                                        # started by this case, and nobody else will end it
        os.kill(sleeper, signal.SIGTERM)
    text = p.communicate()[0]
    good.append(judge("stopped", p.returncode, text + ("THE SLEEPER RAN ON\n" if alive else "the sleeper ended\n"),
                      130, ["the sleeper ended"]))
    # con-leche: a program in its place that answers wrongly in one way each; then its source changed
    exe = top + "/.lake/packages/con-leche/.lake/build/bin/con-leche"
    os.rename(exe, exe + ".real")
    for name, body, want, words in (
            ("con-leche-fewer", "echo 'con-leche: accepted 1 declarations (--verified)'", 1, ["it accepted 1 declarations"]),
            ("con-leche-rejects", 'case "$*" in *--compare*) exec "$0.real" "$@" ;; esac; echo "invalid"; exit 1', 1, ["5 con-leche REJECTS"]),
            ("con-leche-aborts", 'case "$*" in *--compare*) exec "$0.real" "$@" ;; esac; kill -ABRT $$', 3,
             ["exit 134", "did not accept", "NOT CONFIRMED"]),
            ("con-leche-aborts-both", "kill -ABRT $$", 3, ["exit 134", COMP, "NOT CONFIRMED"]),
            ("con-leche-none", "exit 0", 1, ["it accepted  declarations"]),
            ("con-leche-unjustified", 'case "$*" in *--compare*) exit 0 ;; esac; exec "$0.real" "$@"', 1, [COMP]),
            ("also-one-of-two", 'case "$*" in *--compare*) echo "con-leche: theorem Good.sound justified by the solution"; exit 0 ;; esac; exec "$0.real" "$@"', 1, [COMP]),
            ("con-leche-killed", 'case "$*" in *--compare*) kill -9 $$ ;; esac; exec "$0.real" "$@"', 3, [COMP, "NOT CONFIRMED"])):
        open(exe, "w").write("#!/bin/bash\n" + body + "\n")
        os.chmod(exe, 0o755)
        CASES[name] = ("Good", "Good.sound", G, "doppio", want, words, ALSO("Also", G + " ∧ AlsoDef.Fine 3", "Def Cases.AlsoDef", "Cases.AlsoDef") if name[:4] == "also" else {})
        good.append(run(name, "--incremental"))
    os.rename(exe, exe + ".fake")
    os.rename(exe + ".real", exe)
    # the manifest: con-leche's right address and commit, built by a lakefile of this tree
    manifest = open(top + "/lake-manifest.json").read()
    m = json.loads(manifest)
    for q in m["packages"]:
        if "con-leche" in q["name"]:
            q["configFile"] = "../../../con-leche-lakefile.toml"
    write("con-leche-lakefile.toml", open(top + "/.lake/packages/con-leche/lakefile.toml").read())
    write("lake-manifest.json", json.dumps(m, indent=1))
    CASES["con-leche-lakefile"] = ("Good", "Good.sound", G, "doppio", 1, ["by another file than its lakefile.toml", "con-leche-lakefile.toml"], {})
    good.append(run("con-leche-lakefile", "--incremental"))
    m = json.loads(manifest)
    for q in m["packages"]:
        if q["name"] == "Kraken":
            q["configFile"] = "build.toml"
    write("krak/build.toml", open(top + "/krak/lakefile.toml").read())
    write("lake-manifest.json", json.dumps(m, indent=1))
    CASES["third-package-lakefile"] = ("Good", "Good.sound", G, "doppio", 1, ["by another file than its lakefile.toml", "build.toml"], {})
    good.append(run("third-package-lakefile", "--incremental"))
    write("lake-manifest.json", manifest)
    os.rename(top + "/krak/build.toml", top + "/build.toml")
    # the lakefile names another commit than the manifest
    write("lakefile.toml", lakefile.replace(rev, "0" * 40))
    CASES["lakefile-other"] = ("Good", "Good.sound", G, "doppio", 1, ["the lakefile and lake-manifest.json name different packages"], {})
    good.append(run("lakefile-other", "--incremental"))
    write("lakefile.toml", lakefile)
    # Kraken's folder: a link to a folder in it, then a file that cannot be read; sha256sum takes neither
    for name, make in (("kraken-link", lambda p: os.symlink("../other", p)), ("kraken-unreadable", lambda p: os.close(os.open(p, os.O_CREAT, 0)))):
        make(f"{top}/krak/{name}")
        CASES[name] = (*CASES["kraken-held"][:4], 1, [f"krak/{name} is no plain file that can be read"], CASES["kraken-held"][6])
        good.append(run(name, "--incremental"))
        os.rename(f"{top}/krak/{name}", f"{top}/{name}")
    # con-leche's folder: a file more, which the reader's own git settings may hide; then a file changed
    open(top + "/.lake/packages/con-leche/More.lean", "w").write("-- one file more\n")
    write("ignored", "More.lean\n")
    for name, setting in (("con-leche-more-unshown", "[status]\nshowUntrackedFiles = no\n"), ("con-leche-more-ignored", f"[core]\nexcludesFile = {top}/ignored\n")):
        write(name + ".gitconfig", setting)
        CASES[name] = ("Good", "Good.sound", G, "doppio", 1, ["con-leche has changed or added files"], {"env": {"GIT_CONFIG_GLOBAL": f"{top}/{name}.gitconfig"}})
        good.append(run(name, "--incremental"))
    CASES["con-leche-more"] = ("Good", "Good.sound", G, "doppio", 1, ["con-leche has changed or added files"], {})
    good.append(run("con-leche-more", "--incremental"))
    open(top + "/.lake/packages/con-leche/Main.lean", "a").write("\n")
    CASES["con-leche-changed"] = ("Good", "Good.sound", G, "doppio", 1, ["con-leche has changed or added files"], {})
    good.append(run("con-leche-changed", "--incremental"))

    write("RESULT.json", json.dumps({"as required": sum(good), "cases": len(good)}) + "\n")
    print(f"planted: {sum(good)} of {len(good)} as required")
    sys.exit(0 if all(good) else 1)


if __name__ == "__main__":
    main()
