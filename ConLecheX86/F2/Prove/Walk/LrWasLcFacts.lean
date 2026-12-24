import ConLecheX86.F2.Prove.Walk.LrLcFacts
import ConLecheX86.F2.Prove.Walk.LrWasLcCuts

open Kraken.X64

open Kraken.X64.Parser

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.Store

open ConLecheX86.Prove.F7 (cStackSlack)

open ConLecheX86.Prove.F5c (LvOK u32Of StackCells StackFit)

open ConLecheX86.F2.Prove.F5c (LPArgs LPPre LPAcc LPTabDec)

open ConLecheX86.Hand.Lx

namespace ConLecheX86.F2.Prove.Walk.Lr.Was

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open_if_ns ConLecheX86.F2.Prove.Walk

variable [XHost] {V : Tables2} {p : PinP}

theorem gxA_ok {dm dd : Nat} {x : LrArgs V (lvSide p)} {t : MachineData} (G : LcG dm dd x t) (hp : p.pooled = true) {pb : BitVec 64}
    {tws pws : List (BitVec 64)} (hpb : poolBase p.lxb = pb) (htws : tblWs (LSt.init x).lxw = tws) (hpws : poolWs (LSt.init x).lxw = pws) :
    LPPre (gxA x dm pb tws pws).toLPArgs ∧ LxPairsG (gxA x dm pb tws pws) ∧ LxShape x.st pb tws pws ∧ LxAll x.st (lxImg pb tws pws) ∧
      KeyOK (keyAt pws p.usn p.ks.length p.pa) p.ks p.us x.st ∧ pws.length = poolWordsN ∧ PoolOK pb pws ∧ pb.toNat + 8 * pws.length ≤ 2 ^ 64 := by
  have hs := G.side
  have hP := G.args.1
  obtain ⟨hus, hn, htop, hcell, hall⟩ := hs.bounds hP.ok
  obtain ⟨h1, hfit, -⟩ := hs.pa hp
  obtain ⟨-, hrec, hrn, hnm⟩ := hs.pin hp
  obtain ⟨hpl, hsh, hpool, hent⟩ := LxOK.parts hs.lx
  have hkey := keyOK_pin hs.pin hp hs.fix hs.lvls
  have hpf := ConLecheX86.Hand.Prove.F5c.ILPXTop2.pool_fit hs.fix.lxb hpl
  have e : (LSt.init x).lxw = x.li := rfl
  rw [e] at htws hpws
  rw [htws, hpws, hpb] at hsh hent
  rw [hpws] at hpl hrec hrn hnm hkey
  rw [hpws, hpb] at hpool hpf
  rw [hpb] at hrec
  refine ⟨⟨hP.ok, hP.vok, ⟨?_, ⟨?_, ?_⟩, ⟨htop, hcell⟩, ?_, hpf⟩, hP.wlen, hP.wbase, hP.stamps⟩,
    ⟨hpb.symm, rfl, rfl, hs.lvls, hpool, h1, hrec, hrn, hs.fix.us0, hus, hs.fix.pos, hn⟩, hsh, hent, hkey, hpl, hpool, hpf⟩
  · show p.ks.length = min p.ks.length p.us.length
    rw [hs.fix.len, Nat.min_self]
  · show p.pa + p.ks.length ≤ 2 * pws.length
    rw [hpl]; exact hfit
  · intro i hi
    have hi' : i < p.ks.length := hi
    have e1 : (namesAt pws p.pa p.ks.length)[i]'(by simp only [namesAt, List.length_map, List.length_range]; exact hi') = u32Of pws (p.pa + i) := by
      simp only [namesAt, List.getElem_map, List.getElem_range]
    show u32Of pws (p.pa + i) = p.ks.getD i 0
    rw [← e1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    simp only [hnm]
  · intro v hv
    exact hall v (List.mem_of_mem_take hv)

end ConLecheX86.F2.Prove.Walk.Lr.Was
