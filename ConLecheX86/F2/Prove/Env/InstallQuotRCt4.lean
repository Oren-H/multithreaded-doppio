import ConLecheX86.F2.Prove.Env.InstallQuotRCb
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.Env.InstallQuot
open_if_ns ConLecheX86.Prove
open ConLecheX86.Prove.Env.InstallQuot (b0 b4 b5 b6 b7 b8 b11 b12 D envWith Copied RecWords)

open ConLecheX86.Prove.Env.QuotAt (spineDoms recN recCI)

variable [XHost]

attribute [local xnorm] putW_W64 rc_mod8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- **Tail part t4**: `r8` := the list's count + 1, `r9` := 0, and the fall-through into
the cut `env_install_quot__rcopy`. -/
theorem rc_t4 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64)
    (t : MachineData) (M : Nat) (sl : List (BitVec 64)) (lp rhs : Nat) (st' : Store) (img' : StoreImg2)
    (vic : V.Img) (u : MachineData) (hlow : Low V x t u) (hsl : sl.length = 7)
    (hsl5 : sl.getD 5 0#64 = BitVec.ofNat 64 lp) (hrbx : u.regs.rbx.toBitVec.toNat = rhs) (hrhs : rhs < 2 ^ 32)
    (hlp32 : lp < 2 ^ 32) (hqa : quotAtHF2 x.st x.q x.cv = some (recCI x.q x.cv (x.wk.get .quotMkName) lp rhs, st'))
    (hok' : StoreImgOK2 st' img') (hvok' : V.ok st' img' vic) (hvac : V.acc t.regs.r14.toBitVec vic)
    (hgr2 : Grow2 x.img img') (hx2 : x.st.Ext st') (hen2 : EnvRep st' (EnvV.ofT x.E x.wk) img' x.e)
    (hM : 2 ^ 80 ≤ M) : rcObD k V x R ra t M sl lp rhs st' img' vic u := by
  intro hF vcx vdx vdi v8 v9 v10 v11 f dm
  obtain ⟨hdecl, hroom, hp32, hnm32, hA, hB, hnwl, hcnt, hlob, hlo32⟩ := hF
  obtain ⟨hsp, ⟨h14, h15, hdf, hkept⟩, hal, hstk, hst, hacc, hq, hr, h12, h13⟩ := id hlow
  have hacc0 := hacc
  rw [← h14, ← h15] at hacc0
  obtain ⟨hsa0, hva0, hea, hda, hhs⟩ := hacc0
  obtain ⟨heb, hob, hmb, hrb⟩ := hea
  obtain ⟨-, hdb, hbb⟩ := hda
  have hn5 : recN x.q ≤ 5 := by rcases hq with h | h <;> rw [h] <;> decide
  have hjl := hst.jlt
  have hdg := hst.dgeom
  have hetl := hen2.et_le
  have hcap := (Nat.le_of_lt hen2.ews_cap)
  have hebg := hen2.eb_geom
  have h12N : u.regs.r12.toBitVec.toNat = x.d.db.toNat + 32 * x.j := by
    rw [h12, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hi1 : (u.regs.r12.toBitVec + 8#64 - x.d.db).toNat / 8 = 4 * x.j + 1 := by
    rw [h12]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  delta rcPD rcMem F1.Decl.DeclCells
  xrun hk
  xcut (.rcopy sl (recCI x.q x.cv (x.wk.get .quotMkName) lp rhs) st' img' vic
    (rcEws x.e.ews x.e.et ((x.cv.lps.length + 2) / 2) x.cv.name x.cv.type (recN x.q) (x.wk.get .quotMkName) rhs lp))
  · refine ⟨⟨hsp, ⟨h14, h15, hdf, hkept⟩, hal, hstk, hst, hacc, hq, hr, h12, h13⟩, hsl, hqa, rfl, hok', hvok', hvac,
      hgr2, hen2, hdecl, rhs, lp, rfl, hrhs, hlp32, by omega, ?_⟩
    unfold CopyRegs
    refine ⟨rfl, rfl, ?_, ?_, rc_ews_len .., rc_ews_agree _ _ _ _ _ _ _ _ _,
      rc_ews_rec _ _ _ _ _ _ _ _ _ (by omega), by omega, ?_⟩
    · have hc := congrArg BitVec.toNat hcnt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hc ⊢
      omega
    · simp
    · intro j hj
      simp at hj
  · rw [h14, h15] at hm
    rw [rc_lowMem]
    delta EnvCells F1.Decl.DeclCells envWith
    dsimp only
    simp only [rc_ews_len]
    xsep hm
  · show _ - _ < _
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hM))

end ConLecheX86.F2.Prove.Env.InstallQuot
