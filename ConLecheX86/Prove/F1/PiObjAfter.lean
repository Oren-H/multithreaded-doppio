import ConLecheX86.Prove.F1.PiObjMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

variable [XHost]

/-- A word load at word `j` of a read-only word list, stated at the goal. -/
theorem wpS_rdw {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (j : Nat) {addr : BitVec 64}
    (h : ∃ F, P ⊢ (a ↦₆₄ᵣ* W) ∗ F) (hj : j < W.length) (haddr : addr = a + BitVec.ofNat 64 (8 * j))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr .W64 (W.getD j 0#64) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) :=
  let ⟨_, hF⟩ := h; k (rdRO j hF hj haddr)

omit [XHost] in
theorem areaOf_tr {k o : Nat} {c c' : Cells} (h : Tr k o c c') :
    (areaOf k c').b = (areaOf k c).b ∧ (areaOf k c').W.length = (areaOf k c).W.length := by
  unfold areaOf
  split
  · exact ⟨h.2.2.2.1.1, h.2.2.2.1.2.1⟩
  · exact ⟨h.2.2.1.1, h.2.2.1.2.1⟩

omit [XHost] in
theorem areaOf_ok {k : Nat} {c : Cells} (h : c.OK) : (areaOf k c).OK := by
  unfold areaOf; split
  · exact h.2.2
  · exact h.2.1

theorem areaOf_wr {S : BitVec 64} {k : Nat} {c : Cells} (h : ObjAcc S c) :
    X86WP.WrOK (areaOf k c).b (8 * (areaOf k c).W.length) := by
  unfold areaOf; split
  · exact h.2.2.2.2.1.1
  · exact h.2.2.2.1.1

omit [XHost] in
/-- The loop's facts do not read the fuel word, EXCEPT that the keep of the cells (`OSt.tr`, which is
`Cells.Keep`) now says the fuel word is not raised since the call, so a new fuel value
comes with its bound. Everything else - the members, the areas, the tops, the freshness - is untouched by the
fuel word, as before. -/
theorem ost_fuel {x : OArgs} {kvs : List (String × Json)} {sn : Nat} {cc : Cells} (h : OSt x kvs sn cc)
    (f : BitVec 64) (hf : f.toNat ≤ x.c.fuel.toNat) : OSt x kvs sn { cc with fuel := f } :=
  ⟨h.dec, h.mem, ⟨h.tr.1, h.tr.2.1, h.tr.2.2.1, h.tr.2.2.2.1, hf⟩, h.ok, h.top1, h.top2, fst_fuel h.fr f⟩

end ConLecheX86.Prove.F1.PiObj
