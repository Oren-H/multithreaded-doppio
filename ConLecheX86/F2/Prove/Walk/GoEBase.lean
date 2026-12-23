import ConLecheX86.F2.Prove.Walk.GoEC
import ConLecheX86.F2.Prove.Walk.GoMBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.GoM

open_if_ns ConLecheX86.F2.Prove.Walk

/-- The arguments of `inst_rev_go_e` on a body child of a node that `inst_rev_go_m` visits: the cell holds the key's prefix
at `satLbr`. -/
theorem kid_argsE [XHost] {V : Tables2} {dm dd dd' : Nat} {x : GoMArgs V} {t t' : MachineData} {S : BitVec 64}
    {c : St V} {E : Expr} (hx : (goMC V dm true dd).args x t) (hc : StOK x S c)
    (hlp : x.q.on = true → E.hasLevelParam = false) (hdi : t'.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : c.st.decodeE t'.regs.rdi.toBitVec.toNat = some E)
    (hsi : t'.regs.rbp.toBitVec.toNat = satLbr)
    (hcut : lbrCut c.st t'.regs.rdi.toBitVec.toNat satLbr = false)
    (hrsp : x.lim.toNat ≤ t'.regs.rsp.toBitVec.toNat → t'.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd' + x.lim.toNat)
    (h13 : t'.regs.r13 = t.regs.r13 := by kd_r13) :
    (goEC V dm dd').args (kidArgsW x c E (kd48 x.k satLbr)) t' := by
  obtain ⟨-, -, hAD, hkn, hk16, -, htop, -, -, -, -, -, hwb, -, -, -, hlim, -, hr13, hr⟩ := hx
  exact ⟨hc.ok, hc.vok, hc.args, hkn, hk16 rfl, rfl, htop, hdi, hdec, hsi, hcut, hc.wlen, hwb, rfl,
    hc.memo, hc.stamps, hlim, hrsp, by rw [h13]; exact hr13 rfl, RestOK.at hr hAD hc.ext hlp⟩

/-- A child of the node that `inst_rev_go_e` visits has no level names when the memo is shared, at any stage. -/
theorem StOK.noLPE [XHost] {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {t : MachineData} {S : BitVec 64} {c : St V}
    (hc : StOK x S c) (hx : (goEC V dm dd).args x t) {v : NodeE}
    (hv : x.st.viewE? t.regs.rdi.toBitVec.toNat = some v) {ch : Nat} (hk : Kid v ch) {e0 E : Expr}
    (h0 : x.st.decodeE ch = some e0) (hE : c.st.decodeE ch = some E) : x.q.on = true → E.hasLevelParam = false := by
  intro hq
  obtain ⟨-, -, -, -, -, -, -, -, hdec, -, -, -, -, -, -, -, -, -, -, hr⟩ := hx
  rw [decodeE_ext hc.ext h0] at hE
  cases hE
  exact kid_noLP hdec hv hk h0 (hr.2 hq).1

/-- The arguments of `inst_rev_go_e` on a child of a node that it visits itself: the cell as at the entry. -/
theorem kid_argsEE [XHost] {V : Tables2} {dm dd dd' : Nat} {x : GoMArgs V} {t t' : MachineData} {S : BitVec 64}
    {c : St V} {E : Expr} (hx : (goEC V dm dd).args x t) (hc : StOK x S c)
    (hlp : x.q.on = true → E.hasLevelParam = false) (hdi : t'.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : c.st.decodeE t'.regs.rdi.toBitVec.toNat = some E)
    (hsi : t'.regs.rbp = t.regs.rbp)
    (hcut : lbrCut c.st t'.regs.rdi.toBitVec.toNat satLbr = false)
    (hrsp : x.lim.toNat ≤ t'.regs.rsp.toBitVec.toNat → t'.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd' + x.lim.toNat)
    (h13 : t'.regs.r13 = t.regs.r13 := by kd_r13) :
    (goEC V dm dd').args (kidArgsW x c E x.c48) t' := by
  obtain ⟨-, -, hAD, hkn, hk16, hc48, htop, -, -, hbp, -, -, hwb, -, -, -, hlim, -, hr13, hr⟩ := hx
  exact ⟨hc.ok, hc.vok, hc.args, hkn, hk16, hc48, htop, hdi, hdec, by rw [hsi]; exact hbp, hcut, hc.wlen, hwb, rfl,
    hc.memo, hc.stamps, hlim, hrsp, by rw [h13]; exact hr13, RestOK.at hr hAD hc.ext hlp⟩

/-- **A call of `inst_rev_go_e` on a child, from the compound frame**: as `kid_callB`, the cell 3840 holding `cw` before
and after the call. -/
theorem kid_callE [XHost] {V : Tables2} {dm dd : Nat} (he : GoEBelow V dm dd)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {x : GoMArgs V} {c : St V} {E : Expr} {cw : BitVec 64} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr
      (Kraken.Labels.label! "inst_rev_go_e").toBitVec)
    (h48 : 48 ≤ dd) (hdd : dd < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
      (cellsAtW x s.regs.r15.toBitVec s.regs.r14.toBitVec c cw ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : (goEC V dm (dd - 48)).args (kidArgsW x c E cw) (callEntry s 0).noMem)
    (hacc : (goEC V dm (dd - 48)).acc (kidArgsW x c E cw) (callEntry s 0).noMem)
    (hstk : StackAt (dd - 48) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32)
      (ws' : List (BitVec 64)),
      instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s'.regs.rax.toBitVec.toNat, { st := st' }) →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc s.regs.r14.toBitVec vi' → Grow2 c.img img' →
      ws'.length = aWords → MemoInv x.q x.args x.vs.length st' x.gen ws' → StampsLe x.gen ws' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
        (cellsAtW x s.regs.r15.toBitVec s.regs.r14.toBitVec ⟨st', img', vi', gen', ws'⟩ cw ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := kidArgsW x c E cw) (D := dd - 40) (F := F) htgt (he (dd - 48) (by omega)) (by omega)
    (by omega) hmem hal hdf hargs ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', hm', hsl', hc', hg'⟩ := hφ
    subst hc'
    obtain rfl : gen' = x.gen := hg'.1 rfl
    exact hret s' st' img' vi' x.gen ws' hrun hok' hvok' hva' hgr hwl' (hm' rfl) hsl'
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

/-- The access facts of a call of `inst_rev_go_e` at a stage, from those of either walk. -/
theorem kid_accE [XHost] {V : Tables2} {dm dd dd' : Nat} {x : GoMArgs V} {t t' : MachineData}
    {c : St V} {E : Expr} {cw : BitVec 64} (hx : (goMC V dm true dd).acc x t) (hc : StOK x t.regs.r14.toBitVec c)
    (h14 : t'.regs.r14 = t.regs.r14) (h15 : t'.regs.r15 = t.regs.r15) :
    (goEC V dm dd').acc (kidArgsW x c E cw) t' :=
  kid_acc (dd' := dd') (memo := true) (E := E) hx hc h14 h15

end ConLecheX86.F2.Prove.Walk.GoM
