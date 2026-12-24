import ConLecheX86.F2.Prove.Walk.CtxGnCuts
import ConLecheX86.F2.Prove.Walk.CtxGnC
import ConLecheX86.Prove.Walk.AbsGoEnds
import ConLecheX86.F2.Prove.Walk.AbsGoFacts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.CtxGn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk.AbsGo (node_words fv_bit grow_tr)

open ConLecheX86.F2.Prove.Walk

variable [XHost]

theorem go_end {V : Tables2} {mk dd : Nat} {x : GnArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    GnOut V mk dd x R ra t ⟨st, a⟩ :=
  Or.inl (Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩)

theorem LS.OK.ofPw {V : Tables2} {x : GnArgs V} {S : BitVec 64} (hi : StoreImgOK2 x.st x.img) (hv : V.ok x.st x.img x.vi) (ha : V.acc S x.vi) (hl : x.ws.length = aWords) {pw : PW}
    (hm : GnMemo x.st x.d x.vs x.opened pw x.gen x.ws) (hs : StampsLe x.gen x.ws) (hf : pw.fixN = x.pw.fixN) (hp : PwOK x.st x.opened pw) :
    LS.OK x S ⟨x.st, x.img, x.vi, x.ws, pw, x.gen, x.c48⟩ :=
  ⟨hi, hv, ha, Grow2.refl _, Ext.refl _, hl, hm, hs, fun k _ _ => LiveFrom.refl k x.gen x.ws, hf, hp⟩

theorem go_back {V : Tables2} {mk dd : Nat} {x : GnArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} (h13 : st.regs.r13 = t.regs.r13) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) {pw : PW} (hls : LS.OK x t.regs.r14.toBitVec ⟨x.st, x.img, x.vi, x.ws, pw, x.gen, x.c48⟩)
    (hm : st.dmem ⊨ BackMem dd x R ra t ⟨x.st, x.img, x.vi, x.ws, pw, x.gen, x.c48⟩) : GnOut V mk dd x R ra t ⟨st, Kraken.Labels.label! "ctx_back"⟩ :=
  Or.inr ⟨rfl, h13, h14, h15, hdf, hkept, _, hls, ClBack.refl hls.img.wf, hm⟩

theorem GnBack.at_pw {V : Tables2} {dd : Nat} {x : GnArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {pw : PW} (ht : pw.fixN = x.pw.fixN) {st : MachineState}
    (h : GnBack dd { x with pw := pw } R ra t st) : GnBack dd x R ra t st := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ls, hls, hb, hm⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, ls, ⟨hls.img, hls.vok, hls.vacc, hls.grow, hls.ext, hls.len, hls.memo, hls.stamps, hls.live, hls.ptop.trans ht, hls.plc⟩, hb, hm⟩

theorem post_of {V : Tables2} {mk dd : Nat} {x : GnArgs V} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (vi' : V.Img) (ws' : List (BitVec 64)) (pw' : PW) (gen' : BitVec 32) (c' : BitVec 64)
    (hp : clGoF2 x.d x.vs t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ GnMemo st' x.d x.vs x.opened pw' gen' ws' ∧ StampsLe gen' ws' ∧
      (∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws gen' ws') ∧ pw'.fixN = x.pw.fixN ∧ PwOK st' x.opened pw') :
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      CxCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' x.low x.cw pw' ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ c')) ⊢ (ctxGnC V mk dd).post x t.noMem st.noMem :=
  Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right pw' (Entails.sepExists_right c' (SepProp.pure_intro hp)))))))

theorem go_ret {V : Tables2} {mk dd : Nat} {x : GnArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((ctxGnC V mk dd).post x t.noMem st.noMem ∗ R))) :
    GnOut V mk dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩)
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

end ConLecheX86.F2.Prove.Walk.CtxGn
