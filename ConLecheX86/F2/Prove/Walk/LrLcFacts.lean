import ConLecheX86.F2.Prove.Walk.LrLcCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F7 (cStackSlack)
open ConLecheX86.Prove.F5c (LvOK u32Of StackCells StackFit)
open ConLecheX86.F2.Prove.F5c (LPArgs LPPre LPAcc LPTabDec)
open ConLecheX86.Hand.Lx

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

/-- The level walk's answer decodes. -/
theorem lpGo_dec {ks us : List Handle} {c r : Handle} {st st' : Store} (hwf : st.WF2) (hl : LvOK ks us st = true) (hd : (st.decodeE c).isSome)
    (h : lpGo ks us c st = some (r, st')) : (st'.decodeE r).isSome := by
  unfold lpGo at h
  split at h
  · rename_i r0 s hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (ConLecheX86.F2.Prove.F5c.instLPGoTF2_grows c { st := st } r0 s hwf hl hd (LPTabDec.empty st) hs).2.2.1
  · cases h

theorem SideOK.bounds {p : PinP} {st : Store} {img : StoreImg2} {ws : List (BitVec 64)} (h : SideOK p st img ws) (hok : StoreImgOK2 st img) :
    p.usn < 2 ^ 32 ∧ p.ks.length < 2 ^ 32 ∧ p.usn + 4 + p.ks.length ≤ img.top ∧
      (∀ i, i < p.ks.length → (img.us.getD (p.usn + 4 + i) 0).toNat = p.us.getD i 0) ∧ (∀ v ∈ p.us, (st.decodeL v).isSome) := by
  obtain ⟨-, -, -, -, -, hus, hd, -⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hok h.view
  obtain ⟨usL, hv, -, hn, ht, -, hi, hall⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.ls_facts hok hd
  rw [h.lvls] at hv
  obtain rfl := Option.some.inj hv
  have e := h.fix.len
  exact ⟨hus, by rw [← e]; exact hn, by rw [← e]; exact ht, fun i hlt => hi i (by rw [e]; exact hlt), hall⟩

/-- The names' cell in the pool. -/
theorem SideOK.pa {p : PinP} {st : Store} {img : StoreImg2} {ws : List (BitVec 64)} (h : SideOK p st img ws) (hp : p.pooled = true) :
    1 ≤ p.pa ∧ p.pa + p.ks.length ≤ 2 * poolWordsN ∧ 4 * p.pa < 2 ^ 32 := by
  obtain ⟨h1, hrec, hn, -⟩ := h.pin hp
  obtain ⟨-, -, hpool, -⟩ := LxOK.parts h.lx
  obtain ⟨h0, -, hb, -⟩ := hrec
  rw [hn] at hb
  rcases hpool.2.1 with hz | ⟨-, hle, -⟩
  · rw [hz] at hb; simp only [poolRec0] at h0; omega
  · simp only [poolLimit] at hle; simp only [poolWordsN]; omega

variable [XHost] {V : Tables2} {p : PinP}

/-- What `inst_lparams_gx` is given. -/
def gxA (x : LrArgs V (lvSide p)) (dm : Nat) (pb : BitVec 64) (tws pws : List (BitVec 64)) : GXArgs V :=
  ⟨⟨x.st, x.img, x.vi, ⟨pb, pws, .ext p.pa, .arena (p.usn + 4), p.ks, p.us⟩, p.ks.length, x.ws.ws, x.wbase, x.ws.gen, x.lim, lowB dm x⟩, p.lxb, tws, p.usn, p.pa⟩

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

/-- A stage with other words of LX over the same pool. -/
theorem LOK.lx {x : LrArgs V (lvSide p)} {B S : BitVec 64} {c : LSt V (lvSide p)} (h : LOK x B S c) {ws' : List (BitVec 64)}
    (hlx : LxOK c.st p.lxb ws') (hpw : poolWs ws' = poolWs c.lxw) : LOK x B S { c with li := ws' } := by
  have hs : SideOK p c.st c.img c.lxw := h.lok
  refine ⟨h.ok, h.vok, h.vacc, h.grow, h.wlen, h.memo, h.stamps, h.ext, h.args, ?_, h.lacc⟩
  exact (⟨hs.fix, hs.lv, hs.view, hs.link, hs.lvls, hlx, fun hp => by rw [hpw]; exact hs.pin hp, hs.nid, by have := hs.na; unfold NaOK at this ⊢; rw [hpw]; exact this⟩ : SideOK p c.st c.img ws')

end ConLecheX86.F2.Prove.Walk.Lr
